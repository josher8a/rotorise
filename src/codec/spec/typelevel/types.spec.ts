/**
 * The text of a type error that the checker prints for a refused construction.
 */
import { attest } from '@ark/attest'
import { describe, it } from 'vitest'
import { tableEntry } from '../../../Rotorise'

describe('a key of one attribute is refused at construction where the attribute is no key', () => {
    it('names the refusal of a string or number attribute as more than one type, and not as no member', () => {
        attest(() =>
            tableEntry<{ petId: string; tag: string | number }>()({
                PK: ['petId'],
                // @ts-expect-error a key attribute has one type
                GSI1PK: 'tag',
            }),
        ).type.errors('stored as more than one type')
    })
})
