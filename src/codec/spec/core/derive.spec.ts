/**
 * A caller derives a codec from a codec: `pick` keeps some names, and `partial` makes names optional.
 * The derived codec is an ordinary codec, so a patch is written and read through `encode` and `decode`.
 */
import { describe, expect, expectTypeOf, it } from 'vitest'
import {
    array,
    CodecError,
    type Decoded,
    failed,
    fill,
    item,
    number,
    object,
    optional,
    partial,
    pick,
    string,
} from '../../codec'

const Owner = object({ name: string, age: number })
const Pet = object({
    id: string,
    name: string,
    age: optional(number),
    tags: fill(array(string), []),
    owner: Owner,
})
const PetItem = item(Pet)

describe('partial', () => {
    const Patch = item(partial(Pet))

    it('writes each name that a patch holds as the whole write writes it, and no other name', () => {
        const pet = {
            id: 'p1',
            name: 'rex',
            age: 3,
            tags: ['a'],
            owner: { name: 'ann', age: 40 },
        }
        const whole = PetItem.unsafeEncode(pet)
        const subsets = [
            [],
            ['name'],
            ['age'],
            ['tags'],
            ['owner'],
            Object.keys(pet),
        ]
        for (const names of subsets) {
            const patch = Object.fromEntries(
                names.map((name) => [name, pet[name as keyof typeof pet]]),
            )
            expect(Patch.encode(patch)).toEqual(
                Object.fromEntries(
                    names.map((name) => [
                        name,
                        whole[name as keyof typeof whole],
                    ]),
                ),
            )
        }
    })

    it('writes no attribute for an absent fill field, so the stored value stays', () => {
        expect(Patch.encode({ name: 'rex' })).toEqual({ name: { S: 'rex' } })
    })

    it('writes a nested object whole, so a nested object that lacks a required field is refused', () => {
        expect(failed(Patch.encode({ owner: { name: 'ann' } } as never))).toBe(
            true,
        )
    })

    it('reads what it writes', () => {
        const patch = { name: 'rex', owner: { name: 'ann', age: 40 } }
        expect(Patch.decode(Patch.unsafeEncode(patch))).toEqual(patch)
    })

    it('makes only the named fields optional, and keeps the slot of each other name', () => {
        const Renamed = item(partial(Pet, 'name', 'age'))
        const owner = { name: 'a', age: 1 }
        expect(Renamed.encode({ id: 'p1', tags: [], owner })).toEqual({
            id: { S: 'p1' },
            tags: { L: [] },
            owner: { M: { name: { S: 'a' }, age: { N: '1' } } },
        })
        // a write requires a fill field that `partial` does not name, as the whole codec does
        expect(failed(Renamed.encode({ id: 'p1', owner } as never))).toBe(true)
    })

    it('types each field as optional, and keeps the type of the value', () => {
        type Patched = Decoded<ReturnType<typeof partial<typeof Pet>>>
        expectTypeOf<Patched>().toEqualTypeOf<{
            readonly id?: string
            readonly name?: string
            readonly age?: number
            readonly tags?: readonly string[]
            readonly owner?: { readonly name: string; readonly age: number }
        }>()
    })
})

describe('pick', () => {
    const Names = item(pick(Pet, 'id', 'name'))

    it('writes the picked names, and refuses any other name', () => {
        expect(Names.encode({ id: 'p1', name: 'rex' })).toEqual({
            id: { S: 'p1' },
            name: { S: 'rex' },
        })
        expect(
            failed(Names.encode({ id: 'p1', name: 'rex', age: 3 } as never)),
        ).toBe(true)
    })

    it('keeps the slot of each picked name, so a required name stays required', () => {
        expect(failed(Names.encode({ id: 'p1' } as never))).toBe(true)
    })

    it('types the picked names alone', () => {
        type Picked = Decoded<ReturnType<typeof pick<typeof Pet, 'id' | 'age'>>>
        expectTypeOf<Picked>().toEqualTypeOf<{
            readonly id: string
            readonly age?: number
        }>()
    })
})

describe('an open entry and an item codec', () => {
    const Meta = object({ vendorId: string }, [string, optional(string)])

    it('partial keeps the open entry, so a patch writes an open name', () => {
        expect(item(partial(Meta)).encode({ holdId: 'h1' })).toEqual({
            holdId: { S: 'h1' },
        })
    })

    it('pick keeps no open entry, so a write of an open name is refused', () => {
        const Vendor = item(pick(Meta, 'vendorId'))
        expect(
            failed(Vendor.encode({ vendorId: 'v', holdId: 'h1' } as never)),
        ).toBe(true)
    })

    it('derives from an item codec as from its object codec', () => {
        expect(item(partial(PetItem)).encode({ name: 'rex' })).toEqual(
            item(partial(Pet)).encode({ name: 'rex' }),
        )
        expect(item(pick(PetItem, 'id')).encode({ id: 'p1' })).toEqual({
            id: { S: 'p1' },
        })
    })
})

describe('a name that the codec does not declare', () => {
    it('is refused at construction', () => {
        expect(() => pick(Pet, 'colour' as never)).toThrow(CodecError)
        expect(() => partial(Pet, 'colour' as never)).toThrow(
            "'colour' is not a name of this codec",
        )
    })
})
