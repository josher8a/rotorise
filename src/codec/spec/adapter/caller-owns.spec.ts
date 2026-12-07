/**
 * Caller code never escapes a codec as an exception, and a refusal that a caller returns is never
 * changed.
 *
 * A predicate of `refine` and a conversion of `held` are the caller's code. A throw of either is a
 * refusal of the value, so a read of a stored row returns a `CodecError` and a union reads the next
 * option. A container writes its path on the refusal that it receives, so a refusal that an adapter
 * returns reaches each read as a copy, and the error object of the caller keeps its message.
 */
import { describe, expect, it } from 'vitest'
import { CodecError, failed } from '../../../Rotorise'
import {
    discriminatedUnion,
    held,
    item,
    number,
    object,
    refine,
    string,
    union,
} from '../../codec'
import { RecursionRefused } from '../../term'

describe('a refinement whose predicate throws', () => {
    type Url = string & { readonly url: true }
    const isUrl = (text: string): text is Url => {
        new URL(text)
        return true
    }
    const homepage = refine(string, isUrl, { describe: 'a URL' })

    it('refuses the row, as held refuses a conversion that throws', () => {
        expect(homepage.decode({ S: 'not a url' })).toBeInstanceOf(CodecError)
        expect(homepage.encode('not a url' as Url)).toBeInstanceOf(CodecError)
        const Shelter = item(object({ name: string, homepage }))
        expect(
            Shelter.decode({ name: { S: 'Paws' }, homepage: { S: 'x' } }),
        ).toBeInstanceOf(CodecError)
    })

    it('leaves the next option of a union to read the row, on both sides', () => {
        const Link = union([homepage, string])
        expect(Link.decode({ S: 'not a url' })).toBe('not a url')
        expect(Link.encode('not a url' as never)).toEqual({ S: 'not a url' })
    })
})

describe('a refusal that an adapter returns', () => {
    it('names the path of its own read only, and the error of the caller keeps its message', () => {
        const notTitled = new CodecError('the name is not in title case')
        const Name = held(string, string, {
            encode: (text) => text,
            decode: (text) => (text === text.toLowerCase() ? notTitled : text),
        })
        const Pet = item(object({ name: Name }))
        const row = { name: { S: 'rex' } }
        const first = Pet.decode(row)
        const second = Pet.decode(row)
        expect(failed(first) && first.message).toBe(
            'at name: the name is not in title case',
        )
        expect(failed(second) && second.message).toBe(
            'at name: the name is not in title case',
        )
        expect(first).not.toBe(notTitled)
        expect(notTitled.message).toBe('the name is not in title case')
        expect(notTitled.path).toEqual([])
        expect(failed(first) && typeof first.stack).toBe('string')
    })
    it('prints the path in the first line of the stack, and the error of the caller keeps its own line', () => {
        const notTitled = new CodecError('the name is not in title case')
        const Name = held(string, string, {
            encode: (text) => text,
            decode: (text) => (text === text.toLowerCase() ? notTitled : text),
        })
        const read = item(object({ name: Name })).decode({ name: { S: 'rex' } })
        expect(failed(read) && read.stack?.split('\n')[0]).toBe(
            'CodecError: at name: the name is not in title case',
        )
        expect(notTitled.stack?.split('\n')[0]).toBe(
            'CodecError: the name is not in title case',
        )
    })
})

describe('the stack and the cause of a copy', () => {
    const frames = (stack: string | undefined) => stack?.split('\n').slice(1)

    it('the stack of a copy keeps the frames of the original, under the V8 form', () => {
        const notTitled = new CodecError('the name is not in title case')
        const Name = held(string, string, {
            encode: (text) => text,
            decode: (text) => (text === text.toLowerCase() ? notTitled : text),
        })
        const read = item(object({ name: Name })).decode({ name: { S: 'rex' } })
        expect(frames(notTitled.stack)?.length).toBeGreaterThan(0)
        expect(failed(read) && frames(read.stack)).toEqual(
            frames(notTitled.stack),
        )
    })

    it('the stack of a copy keeps every line of an original that has no header', () => {
        const original = new CodecError('r')
        Object.defineProperty(original, 'stack', {
            value: 'f@a.js:1:1\ng@a.js:2:2',
        })
        expect(original.under('name').stack).toBe(
            'CodecError: at name: r\nf@a.js:1:1\ng@a.js:2:2',
        )
    })

    it('the stack of a copy of a copy names the whole path, and keeps the frames', () => {
        const original = new CodecError('r')
        Object.defineProperty(original, 'stack', {
            value: 'CodecError: r\n    at f (a.js:1:1)\n    at g (a.js:2:2)',
        })
        expect(original.under('b').under('a').stack).toBe(
            'CodecError: at a.b: r\n    at f (a.js:1:1)\n    at g (a.js:2:2)',
        )
    })

    it('a refusal keeps the cause that the adapter gave it, at every level', () => {
        const bug = new Error('the schema said no')
        const Name = held(string, string, {
            encode: (text) => text,
            decode: (text) =>
                text === text.toLowerCase()
                    ? new CodecError(
                          'the name is not in title case',
                          'refused',
                          { cause: bug },
                      )
                    : text,
        })
        const read = item(object({ outer: object({ name: Name }) })).decode({
            outer: { M: { name: { S: 'rex' } } },
        })
        expect(failed(read) && read.path).toEqual(['outer', 'name'])
        expect(failed(read) && read.cause).toBe(bug)
        expect(failed(read) && Object.keys(read)).not.toContain('cause')
    })
})

describe('the refusal of a union write', () => {
    const bug = new Error('the schema said no')
    const Name = held(string, string, {
        encode: () =>
            new CodecError('the name is refused', 'refused', { cause: bug }),
        decode: (text) => text,
    })

    it('names the path of the option in its message, at the root, as a read does', () => {
        const Pet = union([object({ name: string }), number])
        const wrote = Pet.encode({ name: 5 } as never)
        const read = Pet.decode({ M: { name: { N: '5' } } } as never)
        expect(failed(read) && read.message.startsWith('at name: ')).toBe(true)
        expect(failed(wrote) && wrote.path).toEqual(['name'])
        expect(
            failed(wrote) &&
                wrote.message.startsWith('at name: no option admits'),
        ).toBe(true)
    })

    it('keeps the kind and the cause of the refusal of the option', () => {
        const Pet = union([object({ name: Name }), number])
        const wrote = Pet.encode({ name: 'rex' } as never)
        expect(failed(wrote) && wrote.path).toEqual(['name'])
        expect(failed(wrote) && wrote.cause).toBe(bug)
        expect(failed(wrote) && wrote.reason).toMatch(
            /^no option admits.*refuses: the name is refused/,
        )
    })

    it('keeps the subclass and the fields of the refusal of the option', () => {
        const Tree = held(string, string, {
            encode: () =>
                new RecursionRefused(
                    { kind: 'never' } as never,
                    'unguarded',
                    'the cycle has no guard',
                ),
            decode: (text) => text,
        })
        const wrote = union([object({ name: Tree }), number]).encode({
            name: 'rex',
        } as never)
        expect(wrote).toBeInstanceOf(RecursionRefused)
        const refused = wrote as RecursionRefused
        expect([refused.term, refused.refusal, refused.path]).toEqual([
            { kind: 'never' },
            'unguarded',
            ['name'],
        ])
        expect(refused.reason).toMatch(
            /^no option admits.*refuses: the cycle has no guard/,
        )
    })

    it('adds no path where the option refuses at no path', () => {
        const wrote = union([string, number]).encode(true as never)
        expect(failed(wrote) && wrote.path).toEqual([])
        expect(
            failed(wrote) && wrote.message.startsWith('no option admits'),
        ).toBe(true)
    })
})

describe('a refusal at a deeper level', () => {
    it('keeps its class and the fields that its class carries', () => {
        const refused = new RecursionRefused(
            { kind: 'never' } as never,
            'unguarded',
            'the cycle has no guard',
        )
        const deeper = refused.under('owner').under(0)
        expect(deeper).toBeInstanceOf(RecursionRefused)
        expect([deeper.term, deeper.refusal, deeper.path]).toEqual([
            { kind: 'never' },
            'unguarded',
            [0, 'owner'],
        ])
        expect(refused.path).toEqual([])
    })
})

describe('a held tag of a discriminated union whose decoded value has no text form', () => {
    const anyTag = {
        '~standard': {
            version: 1,
            vendor: 'test',
            validate: (value: unknown) => ({ value }),
        },
    }
    const build = (decoded: unknown) =>
        discriminatedUnion('species', [
            object({
                species: held(
                    string('D'),
                    anyTag as never,
                    {
                        encode: () => 'D',
                        decode: () => decoded,
                    } as never,
                ),
                name: string,
            }),
            object({ species: string('cat'), name: string }),
        ] as never)

    it('refuses a tag with no prototype as a CodecError, and never as the TypeError of the engine', () => {
        expect(() => build(Object.create(null))).toThrow(CodecError)
    })

    it('refuses a tag whose conversion to text throws as a CodecError, and never as the error of the caller', () => {
        const decoded = {
            toString: () => {
                throw new Error('boom')
            },
        }
        expect(() => build(decoded)).toThrow(CodecError)
    })
})

describe('a value that an adapter of the caller returns', () => {
    // the held side reads the value through its getters, which are code of the caller, so the throw is a refusal of the read
    it('is refused with the text of the throw where a getter of the value throws', () => {
        const Pet = object({ name: string })
        const Named = held(string, Pet, {
            encode: (pet) => pet.name,
            decode: () =>
                ({
                    get name(): string {
                        throw new Error('the getter read the returned value')
                    },
                }) as { name: string },
        })
        const read = Named.decode({ S: 'rex' })
        expect(failed(read) && read.message).toContain(
            'the getter read the returned value',
        )
    })
})
