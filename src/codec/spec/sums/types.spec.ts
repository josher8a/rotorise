/**
 * The type that a union of tagged options reads back.
 */
import { attest } from '@ark/attest'
import { describe, it } from 'vitest'
import type { AttributeCodec } from '../../codec'
import { union } from '../../codec'
import { byPetId, byPetIds, type Order } from './fixtures'

describe('a union whose options are tagged', () => {
    const order = union([byPetId, byPetIds]) satisfies AttributeCodec<Order>

    it('reads back the variant the value was written as', () => {
        attest<Order, ReturnType<typeof order.unsafeDecode>>()
    })
})
