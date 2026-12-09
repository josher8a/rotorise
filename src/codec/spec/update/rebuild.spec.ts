/**
 * A change rebuilds each key that it invalidates, and removes the key of a `null` arm.
 *
 * Key maintenance.
 *
 * The hand-written form is fifty lines whose whole job is: when `status` or `updatedAt` change,
 * also rewrite `GSI1SK`, `GSI2PK` and `GSI2SK`. Every update path has to call it, and a new path
 * that forgot to would leave three indexes pointing at values the item no longer has — the write
 * succeeding, nothing failing, until something reads the index.
 *
 * Kept apart from encoding on purpose. Folding it into a patch would change what patching means
 * against using the schema alone, and it is not the same beast: encoding an attribute needs a
 * codec, rebuilding a key needs only the schema.
 *
 *
 * A key update removes the key of a `null` arm.
 *
 * The key part of a row is a function from a key name to an optional string: a `null` arm gives no
 * key. A key update is that function at the keys that the change touches. A map of `SET` values
 * cannot remove an attribute, so the result has two parts, as the `SET` and `REMOVE` clauses of an
 * `UpdateExpression`. The key that `toEntry` writes for the merged item is in `set`. The key that
 * `toEntry` omits is in `remove`.
 *
 *
 * `patch` against the key-schema shapes a real table reaches for.
 *
 * The simple case — a key built from a plain list of components — is covered elsewhere. These are
 * the rest: a discriminated key with a `null` variant, so an index is sparse; a discriminated key
 * whose variants carry transform tuples; a transform with a default; and the `TAG` discriminant
 * that tends to appear in every key of a single-table design.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import { RotoriseError, tableEntry } from '../../../Rotorise'
import {
    CodecError,
    discriminatedUnion,
    item,
    item as itemOf,
    number,
    object,
    optional,
    partial,
    string,
} from '../../codec'

type Adoption = {
    adoptionId: string
    userId: string
    status: 'DRAFT' | 'READY' | 'PACKING' | 'CANCELED'
    updatedAt: string
    currentLegIndex: number
    adoptionGroupId?: string
}

/** A schema of the size these grow to, minus the parts that do not bear on keys. */
const Adoption = tableEntry<Adoption>()(
    {
        PK: ['adoptionId'],
        SK: ['adoptionId'],
        GSI1PK: ['userId'],
        GSI1SK: ['status', 'updatedAt'],
        GSI2PK: ['status'],
        GSI2SK: ['updatedAt'],
        GSI3PK: [
            { at: 'adoptionGroupId', value: (x?: string) => x, default: '' },
        ],
        GSI3SK: ['adoptionId'],
    },
    {
        codec: itemOf(
            object({
                adoptionId: string,
                userId: string,
                status: string('DRAFT', 'READY', 'PACKING', 'CANCELED'),
                updatedAt: string,
                currentLegIndex: number,
                adoptionGroupId: optional(string),
            }),
        ),
    },
)

const change = {
    status: 'PACKING',
    updatedAt: '2026-08-26T00:00:00.000Z',
} as const

type Pet =
    | { petId: string; status: 'ADOPTED'; owner: string }
    | {
          petId: string
          status: 'AVAILABLE'
          species: 'CAT' | 'DOG'
          shelter: string
      }

const Pets = tableEntry<Pet>()({
    PK: ['petId'],
    GSI1PK: {
        discriminator: 'status',
        spec: { ADOPTED: null, AVAILABLE: ['shelter'] },
    },
    GSI2PK: {
        discriminator: 'status',
        spec: {
            ADOPTED: ['owner'],
            AVAILABLE: {
                discriminator: 'species',
                spec: { CAT: ['shelter'], DOG: null },
            },
        },
    },
    GSI3PK: ['petId'],
})

const adopted = { status: 'ADOPTED', owner: 'ann' } as const

const availableCat = {
    status: 'AVAILABLE',
    species: 'CAT',
    shelter: 's1',
} as const

const availableDog = {
    status: 'AVAILABLE',
    species: 'DOG',
    shelter: 's1',
} as const

/** The key part of the merged item, as `toEntry` writes it, against the two parts of the update. */
const expectAgreement = (
    update: { set: Record<string, unknown>; remove: readonly string[] },
    merged: Pet,
) => {
    const entry: Record<string, unknown> = Pets.unsafeToEntry(merged)
    for (const [name, value] of Object.entries(update.set)) {
        expect(value).toEqual({ S: entry[name] })
    }
    for (const name of update.remove) {
        expect(entry).not.toHaveProperty(name)
        expect(update.set).not.toHaveProperty(name)
    }
}

type Nickname = { petId: string; nickname?: string | undefined }

const Nicknames = tableEntry<Nickname>()({
    PK: ['petId'],
    GSI1PK: 'nickname',
    GSI2PK: ['petId'],
})

type ItemWriter = {
    unsafeToItem: (row: unknown) => Record<string, { S: string }>
    unsafeKeyUpdates: (changed: unknown) => {
        set: Record<string, { S: string }>
    }
}

describe('the keys a change invalidates', () => {
    it('rebuilds exactly the three maintainAdoptionKeys rebuilds', () => {
        const { set: keys } = Adoption.unsafeKeyUpdates(change)

        expect(Object.keys(keys).sort()).toEqual(['GSI1SK', 'GSI2PK', 'GSI2SK'])
        expect(keys.GSI1SK).toEqual({
            S: 'STATUS#PACKING#UPDATEDAT#2026-08-26T00:00:00.000Z',
        })
        expect(keys.GSI2PK).toEqual({ S: 'STATUS#PACKING' })
        expect(keys.GSI2SK).toEqual({ S: 'UPDATEDAT#2026-08-26T00:00:00.000Z' })
    })

    it('leaves alone the keys the change does not touch', () => {
        const { set: keys } = Adoption.unsafeKeyUpdates(change)
        // PK/SK and GSI3 come from adoptionId, GSI1PK from userId — none are changing
        for (const untouched of ['PK', 'SK', 'GSI1PK', 'GSI3PK', 'GSI3SK']) {
            expect(keys).not.toHaveProperty(untouched)
        }
    })

    it('returns nothing when no key component changes', () => {
        expect(Adoption.unsafeKeyUpdates({ currentLegIndex: 1 })).toEqual({
            set: {},
            remove: [],
        })
    })

    it('does not encode the attributes — that is the codec, separately', () => {
        const Patch = item(partial(Adoption.codec))
        expect(Patch.unsafeEncode(change)).toEqual({
            status: { S: 'PACKING' },
            updatedAt: { S: '2026-08-26T00:00:00.000Z' },
        })
        // an UpdateItem is the two put together, by the caller who knows they want both
        expect({
            ...Patch.unsafeEncode(change),
            ...Adoption.unsafeKeyUpdates(change).set,
        }).toEqual({
            status: { S: 'PACKING' },
            updatedAt: { S: '2026-08-26T00:00:00.000Z' },
            GSI1SK: {
                S: 'STATUS#PACKING#UPDATEDAT#2026-08-26T00:00:00.000Z',
            },
            GSI2PK: { S: 'STATUS#PACKING' },
            GSI2SK: { S: 'UPDATEDAT#2026-08-26T00:00:00.000Z' },
        })
    })
})

describe('a component the change does not carry', () => {
    it('is a compile error, not a runtime one', () => {
        // GSI1SK is built from status *and* updatedAt; changing one alone cannot rebuild it.
        // A thunk, so this asserts the type and never runs — the runtime guard below is a backstop
        // for callers who reach this through a cast.
        const _incomplete = () =>
            // @ts-expect-error 'updatedAt' has to be written in the change
            Adoption.unsafeKeyUpdates({ status: 'CANCELED' })
        expect(typeof _incomplete).toBe('function')
    })

    it('is still refused at runtime, for a caller who cast past the type', () => {
        const untyped = Adoption.unsafeKeyUpdates as (c: object) => unknown
        expect(() => untyped({ status: 'CANCELED' })).toThrow(
            /'GSI1SK' is built from 'status', 'updatedAt'.*'updatedAt' is not given.*Write 'updatedAt' in the change/s,
        )
    })

    it('is built when the change writes every component of the key', () => {
        const { set: keys } = Adoption.unsafeKeyUpdates({
            status: 'CANCELED',
            updatedAt: '2026-08-26T00:00:00.000Z',
        })
        expect(keys.GSI1SK).toEqual({
            S: 'STATUS#CANCELED#UPDATEDAT#2026-08-26T00:00:00.000Z',
        })
        expect(keys.GSI2PK).toEqual({ S: 'STATUS#CANCELED' })
    })

    it('is not completed by an attribute that the key does not hold', () => {
        // 'userId' is a component of GSI1PK and not of GSI1SK, so it does not complete the block
        const _wrongAttribute = () =>
            // @ts-expect-error 'updatedAt' has to be written in the change
            Adoption.unsafeKeyUpdates({ status: 'CANCELED', userId: 'u1' })
        expect(typeof _wrongAttribute).toBe('function')
    })

    it('asks for nothing once the change writes the whole block', () => {
        expect(Object.keys(Adoption.unsafeKeyUpdates(change).set)).toHaveLength(
            3,
        )
    })
})

describe('the change of a key that a `null` arm builds', () => {
    it('removes the key of a change into a `null` arm', () => {
        const update = Pets.unsafeKeyUpdates(adopted)
        expect(update.remove).toEqual(['GSI1PK'])
        expect(update.set).toEqual({ GSI2PK: { S: 'OWNER#ann' } })
    })

    it('removes the key of a change into a `null` arm of a nested match', () => {
        const update = Pets.unsafeKeyUpdates(availableDog)
        expect(update.remove).toEqual(['GSI2PK'])
        expect(update.set).toEqual({ GSI1PK: { S: 'SHELTER#s1' } })
    })

    it('sets the key of a change out of a `null` arm', () => {
        const update = Pets.unsafeKeyUpdates(availableCat)
        expect(update.remove).toEqual([])
        expect(update.set).toEqual({
            GSI1PK: { S: 'SHELTER#s1' },
            GSI2PK: { S: 'SHELTER#s1' },
        })
    })

    it('leaves a key out of both parts when the change does not touch the key', () => {
        const update = Pets.unsafeKeyUpdates(adopted)
        expect(update.set).not.toHaveProperty('GSI3PK')
        expect(update.remove).not.toContain('GSI3PK')
    })
})

describe('the agreement of a key update with `toEntry`', () => {
    it('sets the key that toEntry writes, and removes the key that toEntry omits, for an adopted pet', () => {
        expectAgreement(Pets.unsafeKeyUpdates(adopted), {
            petId: 'p1',
            ...adopted,
        })
    })

    it('sets the key that toEntry writes, and removes the key that toEntry omits, for an available cat', () => {
        expectAgreement(Pets.unsafeKeyUpdates(availableCat), {
            petId: 'p1',
            ...availableCat,
        })
    })

    it('sets the key that toEntry writes, and removes the key that toEntry omits, for an available dog', () => {
        expectAgreement(Pets.unsafeKeyUpdates(availableDog), {
            petId: 'p1',
            ...availableDog,
        })
    })
})

describe('the change of a key that an attribute holds', () => {
    it('removes the key of a change that leaves the attribute undefined', () => {
        const update = Nicknames.unsafeKeyUpdates({ nickname: undefined })
        expect(update).toEqual({ set: {}, remove: ['GSI1PK'] })
        const entry: Record<string, unknown> = Nicknames.unsafeToEntry({
            petId: 'p1',
            nickname: undefined,
        })
        expect(entry).not.toHaveProperty('GSI1PK')
    })
})

describe('the type of `remove`', () => {
    it('names the keys that an attribute holds, because the attribute can be absent', () => {
        const { remove } = Nicknames.unsafeKeyUpdates({ nickname: 'rex' })
        expectTypeOf(remove).toEqualTypeOf<readonly 'GSI1PK'[]>()
    })

    it('names the keys whose spec reaches a `null` arm, and no other key', () => {
        const { remove } = Pets.unsafeKeyUpdates(adopted)
        expectTypeOf(remove).toEqualTypeOf<readonly ('GSI1PK' | 'GSI2PK')[]>()
    })
})

describe('the type of an entry holds a key that builds no value as optional', () => {
    const rowOf = (pet: Pet) => Pets.unsafeToEntry(pet)
    const adoptedPet = { petId: 'p1', ...adopted } as const
    const dogPet = { petId: 'p1', ...availableDog } as const

    it('is absent from the row, so the type holds the key as optional for a member that can build it', () => {
        const read = (row: ReturnType<typeof rowOf>) => {
            // @ts-expect-error the row of an adopted pet holds no GSI1PK, so the key can be absent
            const text: string = row.GSI1PK
            return text
        }
        expect(typeof read).toBe('function')
        expect(rowOf(adoptedPet)).not.toHaveProperty('GSI1PK')
        expect(rowOf({ petId: 'p1', ...availableCat })).toHaveProperty(
            'GSI1PK',
            'SHELTER#s1',
        )
    })

    it('holds the key as optional with no value for a member that builds no value', () => {
        const row = Pets.unsafeToEntry(adoptedPet)
        expectTypeOf(row.GSI1PK).toEqualTypeOf<undefined>()
        expect(row).not.toHaveProperty('GSI1PK')
    })

    it('gives the key that a null arm builds the type undefined, as the row holds no such key', () => {
        const key = Pets.unsafeKey('GSI1PK', adoptedPet)
        expectTypeOf(key).toEqualTypeOf<undefined>()
        expect(key).toBeUndefined()
    })

    it('holds a key that each member builds as required, beside the optional key', () => {
        const row = Pets.unsafeToEntry(dogPet)
        expectTypeOf(row.GSI3PK).toEqualTypeOf<'PETID#p1'>()
        expectTypeOf(row.GSI2PK).toEqualTypeOf<undefined>()
        expect(row).toHaveProperty('GSI3PK', 'PETID#p1')
        expect(row).not.toHaveProperty('GSI2PK')
    })
})

describe('shipments', () => {
    type Shipment = {
        TAG: 'SHIPMENT'
        userId: string
        shipmentId: string
        status: 'PENDING' | 'SETTLED'
        createdAt: string
        provider: string
        vendorShipmentId: string
        amount: string
    }
    const Shipments = tableEntry<Shipment>()(
        {
            PK: ['userId'],
            SK: ['TAG', 'shipmentId'],
            GSI1PK: ['TAG', 'status'],
            GSI1SK: ['createdAt'],
            GSI2PK: ['provider'],
            GSI2SK: ['TAG', 'vendorShipmentId'],
        },
        {
            codec: item(
                object({
                    TAG: string('SHIPMENT'),
                    userId: string,
                    shipmentId: string,
                    status: string('PENDING', 'SETTLED'),
                    createdAt: string,
                    provider: string,
                    vendorShipmentId: string,
                    amount: string,
                }),
            ),
        },
    )

    it('rebuilds only the key a status change invalidates, TAG unasked', () => {
        // `TAG: string('SHIPMENT')` admits one value, so the codec supplies it and the signature
        // does not ask. This call carried `{ TAG: 'SHIPMENT' }` as context before the codec was read.
        const { set: keys } = Shipments.unsafeKeyUpdates({ status: 'SETTLED' })
        expect(Object.keys(keys)).toEqual(['GSI1PK'])
        expect(keys.GSI1PK).toEqual({ S: 'TAG#SHIPMENT#STATUS#SETTLED' })
    })

    it('reads a decided TAG that the change writes as a touch of no key', () => {
        // the codec admits one value for TAG, so the write changes no key. TAG joins no block,
        // and the change builds GSI1PK as it does without TAG
        const { set: keys } = Shipments.unsafeKeyUpdates({
            status: 'SETTLED',
            TAG: 'SHIPMENT',
        })
        expect(Object.keys(keys)).toEqual(['GSI1PK'])
        expect(keys.GSI1PK).toEqual({ S: 'TAG#SHIPMENT#STATUS#SETTLED' })
    })

    it('refuses a write of a decided TAG at another value, and names the constant', () => {
        const _otherTag = () =>
            Shipments.unsafeKeyUpdates({
                status: 'SETTLED',
                // @ts-expect-error the entity types TAG as 'SHIPMENT'
                TAG: 'OTHER',
            })
        expect(typeof _otherTag).toBe('function')
        const untyped = Shipments.unsafeKeyUpdates as (c: object) => unknown
        expect(() => untyped({ status: 'SETTLED', TAG: 'OTHER' })).toThrow(
            CodecError,
        )
        expect(() => untyped({ status: 'SETTLED', TAG: 'OTHER' })).toThrow(
            /'TAG' is decided by the codec as 'SHIPMENT'/,
        )
        // the message names the constant and never the written value
        expect(() => untyped({ status: 'SETTLED', TAG: 'OTHER' })).not.toThrow(
            /OTHER/,
        )
        // the constant itself still builds
        expect(
            Object.keys(
                (
                    untyped({ status: 'SETTLED', TAG: 'SHIPMENT' }) as {
                        set: object
                    }
                ).set,
            ),
        ).toEqual(['GSI1PK'])
    })

    it('supplies TAG to every key built from it, not only the first', () => {
        const { set: keys } = Shipments.unsafeKeyUpdates({
            vendorShipmentId: 'p2',
        })
        expect(Object.keys(keys)).toEqual(['GSI2SK'])
    })

    it('touches no key when only a non-key attribute changes', () => {
        expect(Shipments.unsafeKeyUpdates({ amount: '10' })).toEqual({
            set: {},
            remove: [],
        })
    })
})

describe('invoices, with a null variant', () => {
    type Invoice =
        | {
              TAG: 'INVOICE'
              type: 'CARD'
              orgId: string
              invoiceId: string
              status: 'NEW' | 'DONE'
              vendorInvoiceId: string
          }
        | {
              TAG: 'INVOICE'
              type: 'PICKUP'
              orgId: string
              invoiceId: string
              status: 'NEW' | 'DONE'
          }

    const Invoices = tableEntry<Invoice>()({
        PK: ['TAG', 'orgId'],
        SK: ['invoiceId'],
        // PICKUP invoices are absent from GSI1 entirely — a sparse index
        GSI1PK: {
            discriminator: 'type',
            spec: { CARD: ['vendorInvoiceId'], PICKUP: null },
        },
        GSI1SK: {
            discriminator: 'type',
            spec: { CARD: ['TAG', 'orgId'], PICKUP: null },
        },
        GSI2PK: ['status'],
        GSI2SK: ['TAG', 'orgId', 'invoiceId'],
    })

    it('reads components through a discriminated spec, and past the null variant', () => {
        // GSI2PK is built from status alone, so a status change rebuilds it
        const { set: keys } = Invoices.unsafeKeyUpdates({ status: 'DONE' })
        expect(keys.GSI2PK).toEqual({ S: 'STATUS#DONE' })
        // keyUpdates returns keys only — the attribute itself is the caller's to encode
        expect(Object.keys(keys)).toEqual(['GSI2PK'])
    })

    it('treats the discriminator itself as a component', () => {
        // changing `type` moves the invoice in and out of the sparse index, so the
        // components of both GSI1 keys are needed before it can be rebuilt
        // @ts-expect-error vendorInvoiceId, TAG and orgId are all still needed
        const _movesIndex = () => Invoices.unsafeKeyUpdates({ type: 'CARD' })
        expect(typeof _movesIndex).toBe('function')
    })

    it('rebuilds the sparse key when the change writes the whole block', () => {
        // type ties vendorInvoiceId, TAG and orgId through the GSI1 keys, and TAG and orgId tie invoiceId
        const { set: patch } = Invoices.unsafeKeyUpdates({
            type: 'CARD',
            vendorInvoiceId: 'p1',
            TAG: 'INVOICE',
            orgId: 'o1',
            invoiceId: 'i1',
        })
        expect(patch.GSI1PK).toEqual({ S: 'VENDORINVOICEID#p1' })
        expect(patch.GSI1SK).toEqual({ S: 'TAG#INVOICE#ORGID#o1' })
    })
})

describe('a transform with a default', () => {
    type Account = {
        TAG: 'KENNEL'
        orgId: string
        id: string
        provider: string
        externalId?: string
    }
    const Accounts = tableEntry<Account>()({
        PK: ['TAG', 'orgId'],
        SK: ['TAG', 'id'],
        GSI1PK: ['provider'],
        GSI1SK: [
            'TAG',
            { at: 'externalId', value: (x: string) => x, default: '' },
        ],
    })

    it('sees the attribute named inside a transform tuple', () => {
        // @ts-expect-error GSI1SK is built from TAG and the externalId inside the tuple
        const _needsTag = () => Accounts.unsafeKeyUpdates({ externalId: 'e1' })
        expect(typeof _needsTag).toBe('function')
    })

    it('rebuilds it with the transform applied', () => {
        // TAG ties orgId and id through PK and SK
        const { set: patch } = Accounts.unsafeKeyUpdates({
            externalId: 'e1',
            TAG: 'KENNEL',
            orgId: 'o1',
            id: 'a1',
        })
        expect(patch.GSI1SK).toEqual({ S: 'TAG#KENNEL#EXTERNALID#e1' })
    })
})

describe('identity, discriminated with transforms', () => {
    type Identity =
        | { TAG: 'EMAIL'; userId: string; email: string }
        | { TAG: 'PHONE'; userId: string; phone: string }

    const Identities = tableEntry<Identity>()({
        PK: {
            discriminator: 'TAG',
            spec: {
                EMAIL: [
                    'TAG',
                    { at: 'email', value: (x: string) => x.toLowerCase() },
                ],
                PHONE: [
                    'TAG',
                    { at: 'phone', value: (x: string) => x.toLowerCase() },
                ],
            },
        },
        SK: ['TAG'],
        GSI1PK: ['userId'],
    })

    it('collects components from every variant of a discriminated key', () => {
        const _needsBoth = () =>
            // @ts-expect-error TAG and phone are not in the change
            Identities.unsafeKeyUpdates({ email: 'A@B.COM' })
        expect(typeof _needsBoth).toBe('function')
    })

    it('applies the variant transform when rebuilding', () => {
        /**
         * The change carries `TAG`, which selects the EMAIL variant, so `PK` needs `TAG` and
         * `email` and not `phone`. A change without `TAG` reads every variant and has to carry it.
         */
        const { set: keys } = Identities.unsafeKeyUpdates({
            email: 'A@B.COM',
            TAG: 'EMAIL',
        })
        expect(keys.PK).toEqual({ S: 'TAG#EMAIL#EMAIL#a@b.com' })
    })
})

describe('a discriminator that the codec decides', () => {
    type Identity = {
        TAG: 'EMAIL'
        userId: string
        email: string
        phone?: string
    }
    const Identities = tableEntry<Identity>()(
        {
            PK: {
                discriminator: 'TAG',
                spec: { EMAIL: ['TAG', 'email'] },
            },
            SK: ['userId'],
        },
        {
            codec: item(
                object({
                    TAG: string('EMAIL'),
                    userId: string,
                    email: string,
                    phone: string,
                }),
            ),
        },
    )

    it('selects the variant, so a write of its components is complete', () => {
        // the codec decides TAG as EMAIL, so PK reads the EMAIL list
        const { set: keys } = Identities.unsafeKeyUpdates({ email: 'a@b' })
        expect(keys).toEqual({ PK: { S: 'TAG#EMAIL#EMAIL#a@b' } })
    })

    it('reads the codec and not the entity, which can type the attribute wider', () => {
        // `phone` is required: the arm PHONE reads the option that holds the literal PHONE, and an
        // optional `phone` there is refused as a component that can be absent. The attribute that the
        // entity types wider than the codec is `TAG`.
        type Wide = {
            TAG: 'EMAIL' | 'PHONE'
            userId: string
            email: string
            phone: string
        }
        const Wider = tableEntry<Wide>()(
            {
                PK: {
                    discriminator: 'TAG',
                    spec: { EMAIL: ['TAG', 'email'], PHONE: ['TAG', 'phone'] },
                },
            },
            {
                codec: item(
                    object({
                        TAG: string('EMAIL'),
                        userId: string,
                        email: string,
                        phone: string,
                    }),
                ),
            },
        )
        expect(Wider.unsafeKeyUpdates({ email: 'a@b' })).toEqual({
            set: { PK: { S: 'TAG#EMAIL#EMAIL#a@b' } },
            remove: [],
        })
    })
})

describe('a single-key table', () => {
    type Otp = { otpIdentifier: string; code: string; attempts: number }
    const Otps = tableEntry<Otp>()(
        { PK: ['otpIdentifier'], SK: ['otpIdentifier'] },
        {
            codec: item(
                object({
                    otpIdentifier: string,
                    code: string,
                    attempts: number,
                }),
            ),
        },
    )

    it('leaves the keys alone when the identity is not changing', () => {
        expect(Otps.unsafeKeyUpdates({ attempts: 3, code: 'x' })).toEqual({
            set: {},
            remove: [],
        })
    })

    it('rebuilds PK and SK when the identity changes', () => {
        // patching the identity rebuilds PK/SK, which DynamoDB refuses to update —
        // recorded here because the schema cannot yet say which keys are the table's
        const { set: keys } = Otps.unsafeKeyUpdates({ otpIdentifier: 'new' })
        expect(keys).toHaveProperty('PK')
        expect(keys).toHaveProperty('SK')
    })
})

describe('a literal decides a component only when it admits one value', () => {
    type Row = { TAG: 'ROW'; kind: 'A' | 'B'; id: string; label: string }
    const Rows = tableEntry<Row>()(
        {
            PK: ['id'],
            GSI1PK: ['TAG', 'label'],
            GSI2PK: ['kind', 'label'],
        },
        {
            codec: item(
                object({
                    TAG: string('ROW'),
                    kind: string('A', 'B'),
                    id: string,
                    label: string,
                }),
            ),
        },
    )

    it('still asks for a many-valued literal', () => {
        const _needsKind = () =>
            // @ts-expect-error GSI2PK is built from `kind`, and string('A', 'B') decides nothing
            Rows.unsafeKeyUpdates({ label: 'x' })
        expect(typeof _needsKind).toBe('function')
    })

    it('asks for that one only, the single-valued one being settled', () => {
        const { set: keys } = Rows.unsafeKeyUpdates({ label: 'x', kind: 'A' })
        expect(Object.keys(keys).sort()).toEqual(['GSI1PK', 'GSI2PK'])
    })
})

describe('a constant is only ever as good as the codec that claims it', () => {
    type Row =
        | { TAG: 'A'; id: string; label: string }
        | { TAG: 'B'; id: string; label: string }

    /**
     * The declaration is the mistake, so that is where it is reported.
     *
     * One map of attributes describes one variant. `TAG` is typed as the whole union at the
     * boundary, so a `'B'` row reaches a codec admitting only `'A'` — and `TAG` is a component of
     * `GSI1PK`, which is how a mis-description becomes a wrong index entry rather than a wrong
     * field. Refused at `tableEntry`, for the reason `item` refuses the same thing.
     */
    it('refuses a single map of attributes for a union entity', () => {
        const _single = () =>
            tableEntry<Row>()(
                { PK: ['id'], GSI1PK: ['TAG', 'label'] },
                {
                    // @ts-expect-error one map describes one variant and mis-describes the rest
                    codec: item(
                        object({ TAG: string('A'), id: string, label: string }),
                    ),
                },
            )
        expect(typeof _single).toBe('function')
    })

    /**
     * The net beneath it, for a caller who cast past the signature.
     *
     * Before `literal` checked on the way out, this wrote `TAG#B#...` from the row and
     * `TAG#A#...` from the constant, silently, into the same index. The constant was not wrong;
     * the codec making the claim was not keeping it.
     */
    it('refuses a value the claiming codec does not admit, either way', () => {
        const Rows = tableEntry<Row>()(
            { PK: ['id'], GSI1PK: ['TAG', 'label'] },
            {
                codec: item(
                    object({
                        TAG: string('A'),
                        id: string,
                        label: string,
                    }),
                ) as never,
            },
        )
        const b: Row = { TAG: 'B', id: 'i', label: 'l' }

        expect(() => (Rows as never as ItemWriter).unsafeToItem(b)).toThrow(
            CodecError,
        )
        expect(() => string('A').unsafeEncode('B' as 'A')).toThrow(
            "'B' is not one of 'A'",
        )
        // and for a row it does admit, the codec and the constant agree
        const admitted = (Rows as never as ItemWriter).unsafeToItem({
            TAG: 'A',
            id: 'i',
            label: 'l',
        })
        expect(admitted.GSI1PK).toEqual(
            (Rows as never as ItemWriter).unsafeKeyUpdates({ label: 'l' }).set
                .GSI1PK,
        )
    })

    /**
     * A union *is* describable — by a discriminated codec, which can say which variant an item is.
     * What is refused is a codec that cannot: read as a plain attribute, the same union is one `M`
     * value with no variants to ask.
     */
    it('refuses a codec that cannot name a variant', () => {
        // read as one `M` value rather than through `item`, which is the whole difference:
        // an attribute codec has no variants to ask
        const asUnion = discriminatedUnion('TAG', [
            object({ TAG: string('A'), id: string, label: string }),
            object({ TAG: string('B'), id: string, label: string }),
        ])

        expect(() =>
            tableEntry<Row>()(
                { PK: ['id'], GSI1PK: ['TAG', 'label'] },
                {
                    codec: asUnion as never,
                },
            ),
        ).toThrow(RotoriseError)
        expect(() =>
            tableEntry<Row>()(
                { PK: ['id'], GSI1PK: ['TAG', 'label'] },
                {
                    codec: asUnion as never,
                },
            ),
        ).toThrow(/neither an item codec nor a tagged one/)
    })
})

describe('a union entity, described by a tagged codec', () => {
    type Invoice =
        | {
              TAG: 'INVOICE'
              type: 'CARD'
              orgId: string
              invoiceId: string
              status: 'NEW' | 'DONE'
              vendorInvoiceId: string
          }
        | {
              TAG: 'INVOICE'
              type: 'PICKUP'
              orgId: string
              invoiceId: string
              status: 'NEW' | 'DONE'
          }

    const Invoices = tableEntry<Invoice>()(
        {
            PK: ['TAG', 'orgId'],
            SK: ['invoiceId'],
            GSI2PK: ['status'],
            GSI2SK: ['TAG', 'orgId', 'invoiceId'],
            GSI3PK: ['type', 'orgId'],
        },
        {
            codec: item(
                discriminatedUnion('type', [
                    object({
                        TAG: string('INVOICE'),
                        type: string('CARD'),
                        orgId: string,
                        invoiceId: string,
                        status: string('NEW', 'DONE'),
                        vendorInvoiceId: string,
                    }),
                    object({
                        TAG: string('INVOICE'),
                        type: string('PICKUP'),
                        orgId: string,
                        invoiceId: string,
                        status: string('NEW', 'DONE'),
                    }),
                ]),
            ),
        },
    )

    const bank: Invoice = {
        TAG: 'INVOICE',
        type: 'CARD',
        orgId: 'o1',
        invoiceId: 'p1',
        status: 'NEW',
        vendorInvoiceId: 'x1',
    }

    it('round-trips each variant through the keys and back', () => {
        const item = Invoices.unsafeToItem(bank)
        expect(item.PK).toEqual({ S: 'TAG#INVOICE#ORGID#o1' })
        expect(Invoices.unsafeFromItem(item)).toEqual(bank)

        const onchain: Invoice = {
            TAG: 'INVOICE',
            type: 'PICKUP',
            orgId: 'o1',
            invoiceId: 'p2',
            status: 'DONE',
        }
        expect(Invoices.unsafeFromItem(Invoices.unsafeToItem(onchain))).toEqual(
            onchain,
        )
    })

    /** Every variant writes `TAG: string('INVOICE')`, so the variants together decide it. */
    it('reads a constant the variants agree on', () => {
        // GSI2SK is built from TAG, orgId and invoiceId; the block of invoiceId is invoiceId, orgId
        // and type, and TAG is decided and written nowhere
        const { set: keys } = Invoices.unsafeKeyUpdates({
            invoiceId: 'p9',
            orgId: 'o1',
            type: 'CARD',
        })
        expect(keys.GSI2SK).toEqual({
            S: 'TAG#INVOICE#ORGID#o1#INVOICEID#p9',
        })
    })

    it('refuses a write that leaves out a member of the block, the agreed constant aside', () => {
        // @ts-expect-error TAG is decided by the variants; orgId and type are left to write
        const _short = () => Invoices.unsafeKeyUpdates({ invoiceId: 'p9' })
        expect(typeof _short).toBe('function')
        const untyped = Invoices.unsafeKeyUpdates as (c: object) => unknown
        expect(() => untyped({ invoiceId: 'p9' })).toThrow(
            /'GSI2SK' is built from 'TAG', 'orgId', 'invoiceId'.*Write 'orgId', 'type' in the change/s,
        )
    })

    it('agrees with what the codec would have written', () => {
        const moved: Invoice = { ...bank, status: 'DONE' }
        expect(
            Invoices.unsafeKeyUpdates({ status: 'DONE' }).set.GSI2PK,
        ).toEqual(Invoices.unsafeToItem(moved).GSI2PK)
    })

    /**
     * `type` is `string('CARD')` in one variant and `string('PICKUP')` in the other, so it is
     * exactly what the variants do not agree on — deciding it is their whole disagreement. `TAG`
     * is a component of `PK` in the same change and is not asked for, which is the contrast.
     */
    it('does not read a constant the variants disagree on', () => {
        const _needsType = () =>
            // @ts-expect-error GSI3PK is built from `type`, and GSI2SK from invoiceId
            Invoices.unsafeKeyUpdates({ orgId: 'o2' })
        expect(typeof _needsType).toBe('function')

        // with invoiceId written, GSI2SK is satisfied and GSI3PK is what is left short
        const untyped = Invoices.unsafeKeyUpdates as (c: object) => unknown
        expect(() => untyped({ orgId: 'o2', invoiceId: 'p1' })).toThrow(
            /'GSI3PK' is built from 'type', 'orgId'.*'type' is not given/s,
        )

        // and with the whole block written, PK still rebuilds without TAG being mentioned anywhere
        const { set: keys } = Invoices.unsafeKeyUpdates({
            orgId: 'o2',
            type: 'PICKUP',
            invoiceId: 'p1',
        })
        expect(keys.PK).toEqual({ S: 'TAG#INVOICE#ORGID#o2' })
        expect(keys.GSI3PK).toEqual({ S: 'TYPE#PICKUP#ORGID#o2' })
    })
})
