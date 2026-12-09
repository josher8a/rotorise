import {
    array,
    type Attribute,
    type AttributeValue,
    boolean,
    type Decoded,
    discriminatedUnion,
    type Encoded,
    exclude,
    extract,
    item,
    type ItemCodec,
    list,
    number,
    type NumberCodec,
    object,
    optional,
    ref,
    type Result,
    scope,
    string,
    type StringCodec,
    tableEntry,
    tableItem,
    union,
} from 'rotorise'
import { arbitraryOf, checkRoundTrip, rngFrom } from 'rotorise/testing'
import { native } from 'rotorise/native'

type Pet =
    | { petId: string; kind: 'DOG'; ownerId: string }
    | { petId: string; kind: 'CAT' }

export const Pets = tableEntry<Pet>()({
    PK: ['petId'],
    SK: {
        discriminator: 'kind',
        spec: { DOG: ['ownerId'], CAT: null },
    },
})

export const Dog = object({ kind: string('DOG'), name: string, age: optional(number) })
export const Cat = object({ kind: string('CAT'), name: string, lives: number })
export const Animal = union([Dog, Cat])
export const Tagged = discriminatedUnion('kind', [Dog, Cat])
export const Dogs = extract(Animal, object({ kind: string('DOG') }))
export const NotDogs = exclude(Animal, object({ kind: string('DOG') }))
export const { Tree } = scope({
    Tree: object({ name: string, children: optional(array(ref('Tree'))) }),
})
export const Litters = object({ litter: list(string, number), vaccinated: boolean })

export type AnimalValue = Decoded<typeof Animal>
export type AnimalStored = Encoded<typeof Animal>
export const dog: Decoded<typeof Dogs> = { kind: 'DOG', name: 'Rex' }
export const stored = Dogs.unsafeEncode(dog)
export const cat: Decoded<typeof NotDogs> = { kind: 'CAT', name: 'Tom', lives: 9 }
export const sample: Decoded<typeof Tree> = { name: 'pets', children: [{ name: 'dogs' }] }
export const marshalled = native({ removeUndefinedValues: true })
export const roundTrip = checkRoundTrip(item(Dog))
export const generated = arbitraryOf(Animal, rngFrom(1), 3)

// A call that the types refuse, inside a thunk that a function takes: the shape of `expect(() => ...)`.
// The refusal must reach the end of the walk of the key on every compiler.
declare const expectThrow: <T>(actual: T) => { toThrow: () => void }
export const refused = expectThrow(() =>
    tableEntry<Pet>()(
        { PK: ['petId'] },
        // @ts-expect-error an empty separator joins no segments apart
        { separator: '' },
    ),
).toThrow()

// A pin holds when the result and the pin are one type. Assignability in two directions is not enough:
// `any` inside a member is assignable both ways, and so is an intersection against the one object that
// it merges to. The pin states the pin as a type argument, and the rest parameter refuses the call where
// the two types are not identical. The test is the identity that the compiler uses for two
// conditional types, which each compiler resolves alike.
type Unequal<Pinned, Result> = (<T>() => T extends Pinned ? 1 : 2) extends <
    T,
>() => T extends Result ? 1 : 2
    ? []
    : ['the result is not the pin']
declare const pinned: <Pinned>() => <Result>(
    result: Result,
    ...unequal: Unequal<Pinned, Result>
) => Result

// The floor of a pin. A pin names no type of rotorise for the part that it measures, because the identity
// resolves an alias before it compares, and a mutant of the alias then keeps the pin green. So a pin states
// the structure down to the floor, and the floor is: `Attribute` and `AttributeValue` (one value of DynamoDB),
// `Result`, the codec classes (`ItemCodec`, `StringCodec`, `NumberCodec`), and the primitive types.
type Member = Attribute<'S'> | Attribute<'N'> | Attribute<'B'>
type Values = { readonly [name: string]: AttributeValue }
type Sort<Name extends string> =
    | { readonly name: Name; readonly equals: Member }
    | { readonly name: Name; readonly beginsWith: Attribute<'S'> }

// The methods of a table item. One record holds one pin for each key of the table item, so a method
// that a later pass adds with no pin is an error here: `satisfies` asks for each key of `Kennels`. A method
// with more than one form holds one pin for each form.
type Kennel = { petId: string; shelterId: string; name: string; age: number }
export const Kennels = tableItem<Kennel>()(
    { PK: ['petId'], SK: ['name'], GSI1PK: 'shelterId', GSI1SK: ['age'] },
    {
        codec: item(object({ petId: string, shelterId: string, name: string, age: number })),
        key: { partition: 'PK', sort: 'SK' },
        indexes: { GSI1: { partition: 'GSI1PK', sort: 'GSI1SK' } },
    },
)
// The entry of the same schema, with no codec: the row operations of an entry.
export const KennelEntries = tableEntry<Kennel>()(
    { PK: ['petId'], SK: ['name'], GSI1PK: 'shelterId', GSI1SK: ['age'] },
    {
        key: { partition: 'PK', sort: 'SK' },
        indexes: { GSI1: { partition: 'GSI1PK', sort: 'GSI1SK' } },
    },
)
const kennel: Kennel = { petId: 'p1', shelterId: 's1', name: 'Rex', age: 3 }
const ids = { petId: 'p1' } as const
const shelter = { shelterId: 's1' } as const
const older = { age: 4 } as const
type KennelEntry = {
    petId: string
    shelterId: string
    name: string
    age: number
    readonly PK: `PETID#${string}`
    readonly SK: `NAME#${string}`
    readonly GSI1PK: string
    readonly GSI1SK: `AGE#${number}`
}
type KennelRow = {
    readonly petId: Attribute<'S'>
    readonly shelterId: Attribute<'S'>
    readonly name: Attribute<'S'>
    readonly age: Attribute<'N'>
    readonly PK: Attribute<'S'>
    readonly SK: Attribute<'S'>
    readonly GSI1PK: Attribute<'S'>
    readonly GSI1SK: Attribute<'S'>
}
const storedKennel = {
    petId: { S: 'p1' },
    shelterId: { S: 's1' },
    name: { S: 'Rex' },
    age: { N: '3' },
} as const
export const kennelPins = {
    key: {
        plain: pinned<Result<'PETID#p1'>>()(Kennels.key('PK', ids)),
        ofOne: pinned<Result<'s1'>>()(Kennels.key('GSI1PK', shelter)),
        ofEntity: pinned<Result<`NAME#${string}`>>()(Kennels.key('SK', kennel)),
        depth: pinned<Result<`NAME#${string}`>>()(Kennels.key('SK', kennel, { depth: 1 })),
        partial: pinned<Result<`NAME#${string}`>>()(
            Kennels.key('SK', kennel, { allowPartial: true }),
        ),
        boundary: pinned<Result<'NAME#' | `NAME#${string}`>>()(
            Kennels.key('SK', kennel, { allowPartial: true, enforceBoundary: true }),
        ),
    },
    unsafeKey: {
        plain: pinned<'PETID#p1'>()(Kennels.unsafeKey('PK', ids)),
        ofOne: pinned<'s1'>()(Kennels.unsafeKey('GSI1PK', shelter)),
        ofEntity: pinned<`NAME#${string}`>()(Kennels.unsafeKey('SK', kennel)),
        depth: pinned<`NAME#${string}`>()(Kennels.unsafeKey('SK', kennel, { depth: 1 })),
        partial: pinned<`NAME#${string}`>()(
            Kennels.unsafeKey('SK', kennel, { allowPartial: true }),
        ),
        boundary: pinned<'NAME#' | `NAME#${string}`>()(
            Kennels.unsafeKey('SK', kennel, { allowPartial: true, enforceBoundary: true }),
        ),
    },
    keyUpdates: pinned<Result<{ set: Values; remove: readonly 'GSI1PK'[] }>>()(
        Kennels.keyUpdates(older),
    ),
    unsafeKeyUpdates: pinned<{ set: Values; remove: readonly 'GSI1PK'[] }>()(
        Kennels.unsafeKeyUpdates(older),
    ),
    keys: {
        names: pinned<Result<Values>>()(Kennels.keys(['PK', 'SK'], kennel)),
        attributes: pinned<Result<Values>>()(Kennels.keys(kennel)),
    },
    keyCondition: {
        attributes: pinned<Result<{
            readonly partition: { readonly name: 'PK'; readonly value: Member }
            readonly sort?: Sort<'SK'>
        }>>()(Kennels.keyCondition(ids)),
        index: pinned<Result<{
            readonly index: 'GSI1'
            readonly partition: { readonly name: 'GSI1PK'; readonly value: Member }
            readonly sort?: Sort<'GSI1SK'>
        }>>()(Kennels.keyCondition('GSI1', shelter)),
    },
    unsafeKeys: {
        names: pinned<Values>()(Kennels.unsafeKeys(['PK', 'SK'], kennel)),
        attributes: pinned<Values>()(Kennels.unsafeKeys(kennel)),
    },
    unsafeKeyCondition: {
        attributes: pinned<{
            readonly partition: { readonly name: 'PK'; readonly value: Member }
            readonly sort?: Sort<'SK'>
        }>()(Kennels.unsafeKeyCondition(ids)),
        index: pinned<{
            readonly index: 'GSI1'
            readonly partition: { readonly name: 'GSI1PK'; readonly value: Member }
            readonly sort?: Sort<'GSI1SK'>
        }>()(Kennels.unsafeKeyCondition('GSI1', shelter)),
    },
    infer: pinned<KennelEntry>()(Kennels.infer),
    path: [
        pinned<string>()(Kennels.path().name.toString()),
        // @ts-expect-error the entity holds no attribute `nope`, so the path refuses the name
        Kennels.path().nope,
    ],
    encode: pinned<Result<KennelRow>>()(Kennels.encode(kennel)),
    unsafeEncode: pinned<KennelRow>()(Kennels.unsafeEncode(kennel)),
    decode: pinned<Result<Kennel>>()(Kennels.decode(storedKennel)),
    unsafeDecode: pinned<Kennel>()(Kennels.unsafeDecode(storedKennel)),
    codec: pinned<
        ItemCodec<
            Kennel,
            {
                readonly petId: StringCodec
                readonly shelterId: StringCodec
                readonly name: StringCodec
                readonly age: NumberCodec
            }
        >
    >()(Kennels.codec),
} satisfies { [K in keyof typeof Kennels]: unknown }

// The row operations of an entry, which a table item does not have.
export const kennelEntryPins = {
    toEntry: pinned<Result<KennelEntry>>()(KennelEntries.toEntry(kennel)),
    unsafeToEntry: pinned<KennelEntry>()(KennelEntries.unsafeToEntry(kennel)),
    fromEntry: pinned<Kennel>()(
        KennelEntries.fromEntry(KennelEntries.unsafeToEntry(kennel)),
    ),
}

// The entry of a union, with a match key: an arm that names no key gives no key.
const pet: Pet = { petId: 'p1', kind: 'CAT' }
const dogPet = { petId: 'p1', kind: 'DOG', ownerId: 'o1' } as const
const catPet = { petId: 'p1', kind: 'CAT' } as const
export const petPins = {
    // the arm `CAT: null` builds no value, so the row holds no `SK`, and the type holds `SK` as optional
    entryOfUnion: (value: Pet) =>
        pinned<
            | {
                  readonly PK: `PETID#${string}`
                  readonly SK: `OWNERID#${string}`
                  petId: string
                  kind: 'DOG'
                  ownerId: string
              }
            | {
                  readonly PK: `PETID#${string}`
                  readonly SK?: never
                  petId: string
                  kind: 'CAT'
              }
        >()(Pets.unsafeToEntry(value)),
    key: pinned<'PETID#p1'>()(Pets.unsafeKey('PK', { petId: 'p1' })),
    keyOfEntity: pinned<`PETID#${string}`>()(Pets.unsafeKey('PK', pet)),
    keyOfDog: pinned<'OWNERID#o1'>()(Pets.unsafeKey('SK', dogPet)),
    keyOfCat: pinned<undefined>()(Pets.unsafeKey('SK', catPet)),
    keyUpdates: pinned<{ set: Values; remove: readonly 'SK'[] }>()(
        Pets.unsafeKeyUpdates({ kind: 'DOG', ownerId: 'o2' }),
    ),
}

// `ExactDeep` keeps the members of a union that the candidate can be. A name of another member is
// refused where an intersection of the two objects, with disjoint unit types at one property,
// reduces to `never`. Each compiler of the matrix must give each refusal.
type ChosenA = { k: 'a'; x?: number } | { k: 'b'; y?: number }
export const chosenA = tableEntry<ChosenA>()({})
export const chosenAKept = chosenA.unsafeToEntry({ k: 'a', x: 1 })
// @ts-expect-error y belongs to the other member
export const chosenARefused = chosenA.unsafeToEntry({ k: 'a', y: 1 })

type ChosenB = { t?: 'x'; p: string } | { t?: 'y'; q: string }
export const chosenB = tableEntry<ChosenB>()({})
export const chosenBKept = chosenB.unsafeToEntry({ t: 'y', q: 'q' })
// @ts-expect-error p belongs to the member whose optional literal contradicts
export const chosenBRefused = chosenB.unsafeToEntry({ t: 'y', p: 'p', q: 'q' })
// @ts-expect-error p belongs to the member whose optional literal contradicts
export const chosenBOnly = chosenB.unsafeToEntry({ t: 'y', p: 'p' })

type ChosenC = { n: 1; p: string } | { n: 2; q: string }
export const chosenC = tableEntry<ChosenC>()({})
// @ts-expect-error p belongs to the member of the other number
export const chosenCRefused = chosenC.unsafeToEntry({ n: 2, p: 'p' })

type ChosenD = { f: true; p: string } | { f: false; q: string }
export const chosenD = tableEntry<ChosenD>()({})
// @ts-expect-error p belongs to the member of the other boolean
export const chosenDRefused = chosenD.unsafeToEntry({ f: false, p: 'p' })

type ChosenE = { m: 'a' | 'b'; p: string } | { m: 'c'; q: string }
export const chosenE = tableEntry<ChosenE>()({})
export const chosenEKept = chosenE.unsafeToEntry({ m: 'a', p: 'p' })
// @ts-expect-error p belongs to the member of the other literal
export const chosenERefused = chosenE.unsafeToEntry({ m: 'c', p: 'p' })

type ChosenF = { z: null; p: string } | { z: 'x'; q: string }
export const chosenF = tableEntry<ChosenF>()({})
// @ts-expect-error p belongs to the member that holds null
export const chosenFRefused = chosenF.unsafeToEntry({ z: 'x', p: 'p' })

type ChosenG = { r: { s: 'a'; p: string } | { s: 'b'; q: string } }
export const chosenG = tableEntry<ChosenG>()({})
export const chosenGKept = chosenG.unsafeToEntry({ r: { s: 'a', p: 'p' } })
// @ts-expect-error q belongs to the member of the other literal, below a name
export const chosenGRefused = chosenG.unsafeToEntry({ r: { s: 'a', q: 'q' } })
