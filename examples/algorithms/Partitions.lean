/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Search
import Partitions.Sums
import Partitions.Tables
import Partitions.Descend
import Partitions.Next
import Partitions.Main
import Partitions.MainEntry
import Partitions.Domain

namespace Partitions

theorem verified : Claims := by vjl_verify

end Partitions
