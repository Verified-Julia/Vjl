import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem inflate_fixed_lens!.proof : inflate_fixed_lens!.Obligations := by
  vjl_auto2
  all_goals first
    | (intro k k0 k1
       rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
       split
       · unfold fixL; split_ifs <;> first | rfl | (exfalso; lia)
       · first | exact vals k k0 (by vjl_lia) | (unfold fixL; first | exact vals k k0 (by vjl_lia) | vjl_lia))
    | (intro k k0 k1; exact vals k k0 (by vjl_lia))
    | (intro k k0 k1
       rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
       split
       · rfl
       · exact dvals k k0 (by vjl_lia))
    | (intro k k0 k1; exact dvals k k0 (by vjl_lia))
    | assumption
    | skip

theorem inflate_copy_lens!.proof : inflate_copy_lens!.Obligations := by
  vjl_auto2
  all_goals first
    | (intro k k0 k1
       rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
       split
       · first | (congr 1; vjl_lia) | rfl
       · exact vals k k0 (by vjl_lia))
    | (intro k k0 k1
       rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
       split
       · congr 1; vjl_lia
       · exact dvals k k0 (by vjl_lia))
    | (intro k k0 k1; exact vals k k0 (by vjl_lia))
    | (intro k k0 k1; exact dvals k k0 (by vjl_lia))
    | assumption
    | skip

end Inflate
