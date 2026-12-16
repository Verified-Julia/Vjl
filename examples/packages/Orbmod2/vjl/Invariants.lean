/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.ActionSpec
import Orbmod2.PackSpec
import Orbmod2.SeenSpec
import Orbmod2.SearchState

open Vjl Vjl.Logic

namespace Orbmod2.Algorithm

vjl_spec _parity_popcnt_mod2__u64__inbounds
  ensures result = populationParity x

vjl_spec _matact_mod2__vec_u64__i64__u64__i64__inbounds
  requires 0 ≤ n ∧ n ≤ 63 ∧ 1 ≤ offset ∧ offset + n - 1 ≤ M.length
  ensures result = productPrefix M offset x n

vjl_loop _matact_mod2__vec_u64__i64__u64__i64__inbounds.loop1
  invariant ProductLoop M offset x n i_next.1 i_next.2.1 i_iter.1 i_iter.2.1 res
  decreasing n - i_next.1

vjl_spec _mod2_bit__type_u64__Nemo_ZZRingElem__inbounds
  ensures result = ((Packing.odd x).toNat : Int)

vjl_spec _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix returns fresh
  requires MatrixInput gens (dimension gens)
  ensures result.2.1 = dimension gens ∧ PackedColumns gens result.2.1 result.1

vjl_loop _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.loop1 apart g_iter packed
  invariant PackCursor gens g_iter g_next.1 n (g_next.2.1-1) 1 pos packed
  decreasing (gens.length : Int) + 1 - g_next.2.1

vjl_loop _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.loop2 apart g_iter packed
  invariant PackColumn gens g_iter g n (g_state-1) j_next.1 pos packed j_next.2.1 j_iter.1 j_iter.2.1
  decreasing (gens.length : Int) + 1 - g_state, n - j_next.1

vjl_loop _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.loop3 apart g_iter packed
  invariant PackRow gens g_iter g n (g_state-1) j pos packed j_state j_iter.1 j_iter.2.1 i_next.1 i_next.2.1 i_iter.1 i_iter.2.1 x
  decreasing (gens.length : Int) + 1 - g_state, n - j, n - i_next.1

vjl_spec _is_new_mod2!
vjl_spec _is_new_mod2__inbounds!
vjl_spec _find_next_after_mod2!
vjl_loop _find_next_after_mod2!.loop1
  invariant Seen.Scan old_seen seen x i chunk_shift chunk_mask
  decreasing (seen.length : Int) - i

vjl_spec _check_seen_mod2
vjl_loop _check_seen_mod2.loop1
  invariant Seen.Check seen n x_next x_iter
  decreasing (seen.length : Int) + 1 - x_next.2.1

vjl_spec orbmod2

vjl_loop orbmod2.loop1 fresh packed apart res todo res seen res packed seen todo seen packed todo packed
  invariant Frontier gens packed n ngens chunk_shift chunk_mask total res next orb_len seen_cnt seen todo
  decreasing 2*(total-seen_cnt) + (todo.length : Int), 0

vjl_loop orbmod2.loop2 fresh packed apart res todo res seen res packed seen todo seen packed todo packed
  invariant Scanning gens packed n ngens chunk_shift chunk_mask total res next orb_len seen_cnt seen todo x i_next.1 i_next.2.1 i_iter.1 i_iter.2.1
  decreasing 2*(total-seen_cnt) + (todo.length : Int), ngens-i_next.1

vjl_program

end Orbmod2.Algorithm
