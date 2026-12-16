/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Encoding.Types
import Vjl.Proof.Logic.Seg

namespace Vjl.Logic

namespace SS

theorem beq_true_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := by simp [Nat.beq_eq]

theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (beq_true_iff.1 e) h

theorem appendL_eq {α : Type u} : ∀ (a b : List α), appendL a b = a ++ b
  | [], _ => rfl
  | _ :: xs, b => by simp [appendL, appendL_eq xs b]

theorem allIn_iff (ms : List Nat) : ∀ (ks : List Nat), allIn ms ks = true ↔ ∀ k ∈ ks, k ∈ ms
  | [] => by simp [allIn]
  | k :: ks => by simp [allIn, allIn_iff ms ks, memN_iff]

theorem beqNs_iff : ∀ (a b : List Nat), beqNs a b = true ↔ a = b
  | [], [] => by simp [beqNs]
  | [], _ :: _ => by simp [beqNs]
  | _ :: _, [] => by simp [beqNs]
  | a :: as, b :: bs => by simp [beqNs, beqNs_iff as bs, Nat.beq_eq]

theorem _root_.Vjl.Logic.Registers.read_cons (regs : Registers) (i : Nat) (v : SVal) (j : Nat) :
    Registers.read ((i, v) :: regs) j = if j = i then some v else regs.read j := by
  by_cases same : j = i
  · subst j
    simp [Registers.read, lookup]
  · have different : (j == i) = false := by simpa using same
    simp only [Registers.read, lookup, List.lookup_cons, different, ite_eq_right same]

theorem _root_.Vjl.Logic.Registers.read_restrict (keep : List Bool) (regs : Registers) (i : Nat) :
    (regs.restrict keep).read i = if keep.getD i false then regs.read i else none := by
  induction regs with
  | nil => simp [Registers.restrict, Registers.read, lookup]
  | cons binding rest ih =>
    obtain ⟨k, v⟩ := binding
    have mask : getD keep k false = keep.getD k false := by
      rw [getD_eq, List.getD_eq_getElem?_getD]
    cases kept : keep.getD k false <;>
      simp only [Registers.restrict, mask, kept, Registers.read_cons, ih] <;>
      by_cases same : i = k <;> simp only [same, kept, ite_true, ite_false, Bool.false_eq_true]

theorem mem_indexed {α : Type u} : ∀ (k : Nat) (l : List α) (i : Nat) (x : α),
    (i, x) ∈ indexed k l → k ≤ i ∧ l[i - k]? = some x := by
  intro k l
  induction l generalizing k with
  | nil => intro i x h; simp [indexed] at h
  | cons y ys ih =>
    intro i x h
    simp only [indexed, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · obtain ⟨h1, h2⟩ := ih (k + 1) i x h
      refine ⟨by lia, ?_⟩
      have : i - k = (i - (k + 1)) + 1 := by lia
      rw [this]; simpa using h2

namespace EnvL

theorem length_set (env : Env) (d : Nat) (w : Value) : (env.set d w).length = env.length := by
  simp [Env.set]

theorem get_set {env : Env} {d : Nat} (w : Value) (hd : d < env.length) (j : Nat) :
    (env.set d w).get j = if j = d then some w else env.get j := by
  unfold Env.get Env.set
  rw [List.getElem?_set]
  by_cases e : j = d
  · subst e; simp [hd]
  · simp [e, Ne.symm e]

theorem length_restrict (keep : List Bool) (env : Env) :
    (env.restrict keep).length = min keep.length env.length := by
  simp [Env.restrict]

theorem get_restrict {keep : List Bool} {env : Env} {j : Nat} {w : Value} :
    (env.restrict keep).get j = some w ↔ keep.getD j false = true ∧ env.get j = some w := by
  unfold Env.get Env.restrict
  rw [List.getElem?_zipWith, List.getD_eq_getElem?_getD]
  cases keep[j]? with
  | none => simp
  | some k =>
    cases env[j]? with
    | none => simp
    | some o => cases k <;> simp

theorem length_init (n : Nat) (ws : List Value) : n ≤ (Env.init n ws).length := by
  simp [Env.init]; lia

theorem get_init {n : Nat} {ws : List Value} {j : Nat} {w : Value} (h : ws[j]? = some w) :
    (Env.init n ws).get j = some w := by
  have hj : j < ws.length := by
    rcases Nat.lt_or_ge j ws.length with hj | hj
    · exact hj
    · rw [List.getElem?_eq_none hj] at h; cases h
  unfold Env.get Env.init
  rw [List.getElem?_append_left (by simpa using hj)]
  simp [h]

end EnvL

theorem encs_get {objs : List SObj} : ∀ {vs : List SVal} {ws : List Value}, SVal.Encs objs vs ws →
    ∀ {i : Nat} {v : SVal}, vs[i]? = some v → ∃ w, ws[i]? = some w ∧ SVal.Enc objs v w
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hv hs, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, hv⟩
  | _, _, .cons _ hs, i + 1, _, h => by simpa using encs_get hs (by simpa using h)

mutual
theorem ofValue_enc (objs : List SObj) : ∀ (v : Value), Logic.Value.wfB v = true →
    SVal.Enc objs (SVal.ofValue v) v
  | .nothing, _ => .nothing
  | .bool _, _ => .lit
  | .int t x, h => .int (by simpa [Logic.Value.wfB, IntTy.inRangeB] using h)
  | .big _, _ => .big
  | .float _, _ => .raw
  | .str _, _ => .raw
  | .tuple vs, h => .tuple (ofValues_enc objs vs (by simpa [Logic.Value.wfB] using h))
  | .struct _ vs, h => .struct (ofValues_enc objs vs (by simpa [Logic.Value.wfB] using h))
  | .ref _, _ => .raw
  | .sym _, _ => .sym

theorem ofValues_enc (objs : List SObj) : ∀ (vs : List Value), Logic.Value.wfsB vs = true →
    SVal.Encs objs (SVal.ofValues vs) vs
  | [], _ => .nil
  | v :: vs, h => by
    simp only [Logic.Value.wfsB, Bool.and_eq_true] at h
    exact .cons (ofValue_enc objs v h.1) (ofValues_enc objs vs h.2)
end

theorem _root_.Vjl.Logic.Registers.Enc.mono {regs : Registers} {objs objs' : List SObj} {env : Env} (hr : Registers.Enc regs objs env)
    (hx : ObjsSub objs objs') : Registers.Enc regs objs' env := by
  intro i v hv
  obtain ⟨w, hw, he⟩ := hr i v hv
  exact ⟨w, hw, SVal.Enc.mono hx he⟩

theorem St.arg_enc {st : St} {env : Env} (hr : Registers.Enc st.regs st.objs env) :
    ∀ {a : Arg} {v : SVal}, Arg.wfB a = true → st.arg a = some v →
      ∃ w, env.arg a = some w ∧ SVal.Enc st.objs v w
  | .var i, _, _, h => hr i _ h
  | .const c, v, hw, h => by
    simp only [St.arg, Option.some.injEq] at h
    subst h
    exact ⟨c, rfl, ofValue_enc _ c hw⟩

theorem St.args_enc {st : St} {env : Env} (hr : Registers.Enc st.regs st.objs env) :
    ∀ {as : List Arg} {vs : List SVal}, Arg.wfsB as = true → st.args as = some vs →
      ∃ ws, env.args as = some ws ∧ SVal.Encs st.objs vs ws
  | [], vs, _, h => by
    simp only [St.args, Option.some.injEq] at h; subst h; exact ⟨[], rfl, .nil⟩
  | a :: as, vs, hw, h => by
    simp only [Arg.wfsB, Bool.and_eq_true] at hw
    simp only [St.args] at h
    cases ha : st.arg a with
    | none => rw [ha] at h; cases h
    | some v =>
      cases has : st.args as with
      | none => rw [ha, has] at h; cases h
      | some vs' =>
        rw [ha, has] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨w, hw1, he⟩ := St.arg_enc hr hw.1 ha
        obtain ⟨ws, hws, hes⟩ := St.args_enc hr hw.2 has
        exact ⟨w :: ws, by simp [Env.args, hw1, hws], .cons he hes⟩

theorem rep_set {c : RCtx} {st : St} {env : Env} {h : Heap} {d : Nat} {v : SVal} {w : Value}
    (H : St.Rep c st env h) (hv : SVal.Enc st.objs v w) (hd : d < c.nvars) :
    St.Rep c (st.set d v) (env.set d w) h := by
  obtain ⟨hn, hr, hh⟩ := H
  have hd' : d < env.length := Nat.lt_of_lt_of_le hd hn
  refine ⟨by rw [EnvL.length_set]; exact hn, ?_, hh⟩
  intro i u hu
  simp only [St.set, Registers.write, Registers.read_cons] at hu
  rw [EnvL.get_set w hd']
  by_cases e : i = d
  · subst e; simp at hu; subst hu; exact ⟨w, by simp, hv⟩
  · simp only [e, ite_false] at hu ⊢; exact hr i u hu

theorem rep_restrict {c : RCtx} {st : St} {env : Env} {h : Heap} {keep : List Bool}
    (H : St.Rep c st env h) (hk : keep.length = c.nvars) :
    St.Rep c (st.restrict keep) (env.restrict keep) h := by
  obtain ⟨hn, hr, hh⟩ := H
  refine ⟨by rw [EnvL.length_restrict]; lia, ?_, hh⟩
  intro i u hu
  simp only [St.restrict, Registers.read_restrict] at hu
  split at hu <;> rename_i hki
  case isFalse => contradiction
  obtain ⟨w, hw, he⟩ := hr i u hu
  exact ⟨w, EnvL.get_restrict.2 ⟨hki, hw⟩, he⟩

theorem rep_enter {c : RCtx} {st : St} {env : Env} {h : Heap} {vs : List SVal} {ws : List Value} (n : Nat)
    (H : St.Rep c st env h) (hv : SVal.Encs st.objs vs ws) :
    St.Rep {c with nvars := n} (st.enter vs) (Env.init n ws) h := by
  obtain ⟨_, _, hh⟩ := H
  refine ⟨EnvL.length_init n ws, ?_, hh⟩
  intro i u hu
  have hm := mem_indexed 0 vs i u (mem_of_lookup hu)
  simp only [Nat.sub_zero] at hm
  obtain ⟨w, hw, he⟩ := encs_get hv hm.2
  exact ⟨w, EnvL.get_init hw, he⟩

theorem rep_leave {c c' : RCtx} {st st' : St} {env : Env} {h h' : Heap}
    (H : St.Rep c st env h) (H' : St.HeapRep c' st' h') (hc : c' = {c with nvars := c'.nvars})
    (hx : ObjsSub st.objs st'.objs) : St.Rep c (st'.leave st) env h' := by
  obtain ⟨hn, hr, _⟩ := H
  rw [hc] at H'
  exact ⟨hn, Registers.Enc.mono hr hx, H'⟩

end SS

end Vjl.Logic
