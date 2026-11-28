/**
 * The order of a 2x2 product: one axis separates by names, and the other by the literal `status`.
 */
import { discriminatedUnion, object, optional, string } from '../../codec'

export type Order =
    | {
          readonly status: 'placed'
          readonly petId: string
          readonly shipDate?: string
      }
    | { readonly status: 'delivered'; readonly petId: string }
    | { readonly status: 'placed'; readonly petIds: string }
    | { readonly status: 'delivered'; readonly petIds: string }

export const byPetId = discriminatedUnion('status', [
    object({
        status: string('placed'),
        petId: string,
        shipDate: optional(string),
    }),
    object({ status: string('delivered'), petId: string }),
])

export const byPetIds = discriminatedUnion('status', [
    object({ status: string('placed'), petIds: string }),
    object({ status: string('delivered'), petIds: string }),
])
