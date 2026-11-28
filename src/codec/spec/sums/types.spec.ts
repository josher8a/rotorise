/**
 * The type that a union of tagged options reads back.
 */
import { attest } from '@ark/attest'
import { describe, it } from 'vitest'
import type { AttributeCodec } from '../../codec'
import {
    discriminatedUnion,
    object,
    optional,
    string,
    union,
} from '../../codec'

type Order =
    | {
          readonly status: 'placed'
          readonly petId: string
          readonly shipDate?: string
      }
    | { readonly status: 'delivered'; readonly petId: string }
    | { readonly status: 'placed'; readonly petIds: string }
    | { readonly status: 'delivered'; readonly petIds: string }

const byPetId = discriminatedUnion('status', [
    object({
        status: string('placed'),
        petId: string,
        shipDate: optional(string),
    }),
    object({ status: string('delivered'), petId: string }),
])

const byPetIds = discriminatedUnion('status', [
    object({ status: string('placed'), petIds: string }),
    object({ status: string('delivered'), petIds: string }),
])

describe('a union whose options are tagged', () => {
    const order = union([byPetId, byPetIds]) satisfies AttributeCodec<Order>

    it('reads back the variant the value was written as', () => {
        attest<Order, ReturnType<typeof order.unsafeDecode>>()
    })
})
