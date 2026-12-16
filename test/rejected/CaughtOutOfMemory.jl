# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function f()
    @ensures result == 2
    try
        x = big(2)^1_099_511_627_776
        return 2
    catch
        return 1
    end
end
