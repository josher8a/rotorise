import { defineConfig } from 'vitest/config'

export default defineConfig({
    test: {
        globalSetup: ['setupVitest.ts'],
        setupFiles: ['src/codec/spec/shadow.setup.ts'],
    },
})
