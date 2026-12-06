/**
 * The Standard Schema interface, version 1: types only, from https://standardschema.dev.
 * The copy adds no dependency.
 *
 * The library reads a foreign schema through `validate` only. A `validate` result can be a `Promise`.
 * The `| undefined` beside an optional field admits an explicit `undefined` under `exactOptionalPropertyTypes`.
 */

export type StandardSchemaV1<Input = unknown, Output = Input> = {
    readonly '~standard': StandardSchemaProps<Input, Output>
}

/** `types` is optional, as the standard declares it. A foreign schema may omit it. */
export type StandardSchemaProps<Input = unknown, Output = Input> = {
    readonly version: 1
    readonly vendor: string
    readonly validate: (
        value: unknown,
    ) => StandardResult<Output> | Promise<StandardResult<Output>>
    readonly types?: StandardTypes<Input, Output> | undefined
}

export type StandardResult<Output> =
    | { readonly value: Output; readonly issues?: undefined }
    | { readonly issues: readonly StandardIssue[] }

export type StandardIssue = {
    readonly message: string
    readonly path?:
        | readonly (PropertyKey | { readonly key: PropertyKey })[]
        | undefined
}

/** The input type and the output type, which exist at the type level only. */
export type StandardTypes<Input, Output> = {
    readonly input: Input
    readonly output: Output
}

export type StandardInput<S extends StandardSchemaV1> = NonNullable<
    S['~standard']['types']
>['input']
