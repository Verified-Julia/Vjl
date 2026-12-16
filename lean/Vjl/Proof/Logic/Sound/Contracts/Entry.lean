/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Contracts.Live

namespace Vjl.Logic

namespace SS

theorem mem_regsOf (σ : Sig) : ∀ (k : Nat) (ms : List MV) (i : Nat) (v : SVal),
    (i, v) ∈ regsOf σ k ms → k ≤ i ∧ ∃ m, ms[i - k]? = some m ∧ v = pval σ i m
  | _, [], _, _, h => by simp [regsOf] at h
  | k, m :: ms, i, v, h => by
    simp only [regsOf, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨Nat.le_refl _, m, by simp, rfl⟩
    · obtain ⟨h1, m', h2, h3⟩ := mem_regsOf σ (k + 1) ms i v h
      refine ⟨by lia, m', ?_, h3⟩
      have : i - k = (i - (k + 1)) + 1 := by lia
      rw [this]; simpa using h2

theorem mvVal_enc {h : Heap} {w : Value} {objs : List SObj} {i : Nat} {s : Stamp} :
    ∀ {m : MV}, MVHold h w m → objs[i]? = some (mvObj s m) → SVal.Enc objs (mvVal i m) w
  | ⟨.vec _, _, _⟩, H, hk => by rw [H.1]; exact SObj.enc_of_live hk (by simp [mvObj])
  | ⟨.vecvec _, _, (_, _)⟩, H, hk => by rw [H.1]; exact SObj.enc_of_live hk (by simp [mvObj])
  | ⟨.mstruct _ _, _, _⟩, H, hk => by rw [H.1]; exact SObj.enc_of_live hk (by simp [mvObj])
  | ⟨.int _, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.big, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.bool, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.float, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.str, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.nothing, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.sym _, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.tagged _ _, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.raw, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.tuple _, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.struct _ _, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2
  | ⟨.list _, x, _⟩, H, _ => by rw [H.1]; exact Ty.sval_enc _ _ x H.2

theorem lt_of_isVec {α : Type} {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (H : IsVec h r enc ok xs element) : r < h.length := (List.getElem?_eq_some_iff.1 H.1).1

theorem reach_lt_vv {α : Type} {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} (H : IsVecVec h r refs enc ok xss element) : ∀ q ∈ r :: refs, q < h.length := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact (List.getElem?_eq_some_iff.1 H.1).1
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hk' : k < xss.length := by rw [← H.2.1]; exact hk
    have := lt_of_isVec (H.2.2.2 k hk')
    simpa [List.getD_eq_getElem?_getD, hk] using this

theorem entry_obj {h₀ : Heap} {w : Value} (s : Stamp) (hs : s = .entry ∨ s = .other) :
    ∀ {m : MV}, MVHold h₀ w m → (∀ q ∈ (mvObj s m).reach, q < h₀.length) →
      (mvObj s m).StampOk h₀ ∧ (mvObj s m).epoch = 0 ∧ ∀ b, (mvObj s m).stamp ≠ .alloc b
  | ⟨.vec _, _, _⟩, _, hr => by
    refine ⟨?_, rfl, by rcases hs with rfl | rfl <;> simp [mvObj, SObj.stamp]⟩
    unfold SObj.StampOk
    rcases hs with rfl | rfl <;> simp only [mvObj, SObj.stamp] <;> first | exact hr | trivial
  | ⟨.vecvec _, _, (_, _)⟩, _, hr => by
    refine ⟨?_, rfl, by rcases hs with rfl | rfl <;> simp [mvObj, SObj.stamp]⟩
    unfold SObj.StampOk
    rcases hs with rfl | rfl <;> simp only [mvObj, SObj.stamp] <;> first | exact hr | trivial
  | ⟨.mstruct _ _, _, _⟩, _, hr => by
    refine ⟨?_, rfl, by rcases hs with rfl | rfl <;> simp [mvObj, SObj.stamp]⟩
    unfold SObj.StampOk
    rcases hs with rfl | rfl <;> simp only [mvObj, SObj.stamp] <;> first | exact hr | trivial
  | ⟨.int _, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.big, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.bool, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.float, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.str, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.nothing, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.sym _, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.tagged _ _, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.raw, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.tuple _, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.struct _ _, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩
  | ⟨.list _, _, _⟩, _, _ => ⟨trivial, rfl, by simp [mvObj, SObj.stamp]⟩

theorem reach_entry {h : Heap} {w : Value} (s : Stamp) : ∀ {m : MV}, MVHold h w m →
    (∀ q ∈ (mvObj s m).reach, q < h.length) ∧ (mvObj s m).Holds h
  | ⟨.vec _, _, _⟩, H => ⟨by simp only [mvObj, SObj.reach, List.mem_singleton]; rintro q rfl; exact lt_of_isVec H.2, H.2⟩
  | ⟨.vecvec _, _, (_, _)⟩, H => ⟨reach_lt_vv H.2, H.2⟩
  | ⟨.mstruct _ _, _, _⟩, H => ⟨by simp only [mvObj, SObj.reach, List.mem_singleton]; rintro q rfl; exact (List.getElem?_eq_some_iff.1 H.2.1).1, ⟨_, H.2.1, Ty.svals_encs [] _ _ H.2.2⟩⟩
  | ⟨.int _, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.big, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.bool, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.float, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.str, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.nothing, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.sym _, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.tagged _ _, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.raw, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.tuple _, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.struct _ _, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩
  | ⟨.list _, _, _⟩, _ => ⟨by simp [mvObj, SObj.reach], trivial⟩

def ctx0 (h₀ : Heap) (args : List Value) (ms : List MV) : RCtx :=
  ⟨h₀, 0, args, ms.map (mvObj .entry), ms.length⟩

theorem takeL_get {α : Type u} : ∀ {k : Nat} {xs : List α} {i : Nat} {x : α},
    (takeL k xs)[i]? = some x → i < k ∧ xs[i]? = some x
  | 0, _, _, _, h => by simp [takeL] at h
  | _ + 1, [], _, _, h => by simp [takeL] at h
  | k + 1, y :: ys, 0, x, h => by simp only [takeL, List.getElem?_cons_zero] at h; exact ⟨by lia, by simpa using h⟩
  | k + 1, y :: ys, i + 1, x, h => by
    simp only [takeL, List.getElem?_cons_succ] at h
    obtain ⟨h1, h2⟩ := takeL_get h
    exact ⟨by lia, by simpa using h2⟩

theorem grefsFrom_length : ∀ (k n : Nat), (grefsFrom k n).length = n
  | _, 0 => rfl
  | k, n + 1 => by simp [grefsFrom, grefsFrom_length (k + 1) n]

theorem grefsFrom_get : ∀ (k n r : Nat), r < n → (grefsFrom k n)[r]? = some (.ref (k + r))
  | _, 0, _, h => by lia
  | k, n + 1, 0, _ => by simp [grefsFrom]
  | k, n + 1, r + 1, h => by
    simp only [grefsFrom, List.getElem?_cons_succ]
    rw [grefsFrom_get (k + 1) n r (by lia)]
    congr 2; lia

theorem full_length (σ : Sig) (args : List Value) :
    (σ.full args).length = args.length + σ.nest.length + σ.nglob := by
  rw [full_eq', appendL_eq, appendL_eq, List.length_append, List.length_append, grefsFrom_length,
    nestArgs_length]
  lia

theorem full_left {σ : Sig} {args : List Value} {i : Nat} (hi : i < args.length) :
    (σ.full args)[i]? = args[i]? := by
  rw [full_eq', appendL_eq, List.getElem?_append_left hi]

theorem nestArgs_full {σ : Sig} {args : List Value} (hk : σ.nreal = args.length) : NestArgs σ (σ.full args) := by
  intro j r p hj hr
  have hjl : j < σ.nest.length := (List.getElem?_eq_some_iff.1 hj).1
  rw [hk] at hr ⊢
  rw [full_eq', appendL_eq, appendL_eq, List.getElem?_append_right (by lia), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [nestArgs_length]; exact hjl), nestArgs_get hj, nthV_append_left hr]

theorem entry_objEnc {h₀ : Heap} {ts : List Ty} {ws : List Value} {xs : Ty.Ms ts} {ms : List MV}
    (H : MVsHold h₀ ts ws xs ms) :
    ∀ k w', Ty.isObj (getD ts k .nothing) = true → ws[k]? = some w' →
      SVal.Enc (ms.map (mvObj .entry)) (.obj k) w' := by
  intro k w' hob hw
  have hk : k < ms.length := by rw [mvs_length H.1]; exact isObj_getD hob
  have hm := H.2.2 k ms[k] w' (List.getElem?_eq_getElem hk) hw
  have hty := nth_getD (mvs_get H.1 (List.getElem?_eq_getElem hk))
  have ho : Ty.isObj ms[k].ty = true := by rw [← hty]; exact hob
  have he := mvVal_enc (s := .entry) (objs := ms.map (mvObj .entry)) (i := k) hm (by simp [hk])
  rwa [mvVal_obj ho] at he

theorem entry_rep {h₀ : Heap} {σ : Sig} {args : List Value} {xs : Ty.Ms σ.params} {ms : List MV}
    (H : MVsHold h₀ σ.params (σ.full args) xs ms) (n : Nat) (hk : σ.nreal = args.length) :
    St.Rep (wn (ctx0 h₀ (σ.full args) ms) n) (St.init σ ms) (Env.init n args) h₀ := by
  refine ⟨EnvL.length_init n args, ?_, ?_⟩
  · intro i v hv
    obtain ⟨-, m, hm', rfl⟩ := mem_regsOf σ 0 (takeL σ.nreal ms) i v (mem_of_lookup hv)
    rw [Nat.sub_zero] at hm'
    obtain ⟨hik, hm⟩ := takeL_get hm'
    have hw : i < args.length := by lia
    have hA : (σ.full args)[i]? = some args[i] := by
      rw [full_left hw, List.getElem?_eq_getElem hw]
    have hh := H.2.2 i m args[i] hm hA
    refine ⟨args[i], EnvL.get_init (List.getElem?_eq_getElem hw), ?_⟩
    have he0 := mvVal_enc (s := .entry) (objs := ms.map (mvObj .entry)) (i := i) hh (by simp [hm])
    have hN := nestArgs_full (σ := σ) hk
    exact nestPatch_enc (base := σ.nreal) (entry_objEnc H) hA σ.nest 0
      (fun j r p h hr => by simpa using hN j r p h hr) he0
  · have hob : (St.init σ ms).objs = ms.map (mvObj .entry) := by simp [St.init, map]
    refine ⟨?_, ?_, Nat.le_refl _, ⟨Nat.le_refl _, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
    rotate_left 2
    · intro k hk; cases hk
    · intro i _; simp only [hob, wn, ctx0]
    · intro i _ _; simp only [hob, wn, ctx0]
    · simp only [hob, wn, ctx0, Nat.le_refl]
    · intro o ho
      rw [hob] at ho
      simp only [List.mem_map] at ho
      obtain ⟨m, hm, rfl⟩ := ho
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      have hw : i < (σ.full args).length := by rw [H.2.1]; exact hi
      have hh := H.2.2 i ms[i] (σ.full args)[i] (by simp [hi]) (List.getElem?_eq_getElem hw)
      obtain ⟨hr, hho⟩ := reach_entry .entry hh
      obtain ⟨hs, he, ha⟩ := entry_obj .entry (Or.inl rfl) hh hr
      exact ⟨hho, hs, by rw [he]; exact Nat.zero_lt_one, fun b hb => absurd hb (ha b)⟩
    · intro j k oj ok _ hk b hb
      rw [hob] at hk
      simp only [List.getElem?_map] at hk
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hk
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_getElem? hm)
      have hw : i < (σ.full args).length := by rw [H.2.1]; exact hi
      have hh := H.2.2 i ms[i] (σ.full args)[i] (by simp [hi]) (List.getElem?_eq_getElem hw)
      obtain ⟨hr, _⟩ := reach_entry .entry hh
      exact absurd hb ((entry_obj .entry (Or.inl rfl) hh hr).2.2 b)

end SS

end Vjl.Logic
