# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function scale_reading(multiplier::BigInt, reading::BigInt, reference::BigInt)
    @requires abs(VjlReal(reading) - reference) <= (VjlReal(1) / 100) * abs(VjlReal(reference))
    @ensures abs(VjlReal(result) - VjlReal(multiplier) * reference) <= (VjlReal(1) / 100) * abs(VjlReal(multiplier) * reference)
    return multiplier * reading
end
