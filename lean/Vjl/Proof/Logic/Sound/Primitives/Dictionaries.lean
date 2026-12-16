/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.Arithmetic

namespace Vjl.Logic

private theorem encode_dictRows (k v : IntTy) (rows : (dictRows k v).M) :
    Ty.enc (dictRows k v) rows = IntDict.encode k v (IntDict.ofFields rows) := by
  simp [dictRows, Ty.enc, Ty.encs, IntDict.encode, IntDict.ofFields, Function.comp_def]

private theorem dictRows_valid {k v : IntTy} {rows : (dictRows k v).M} (ok : Ty.ok (dictRows k v) rows) :
    ∀ p ∈ IntDict.ofFields rows, k.InRange p.1 ∧ v.InRange p.2 := by
  intro p member
  obtain ⟨row, original, rfl⟩ := List.mem_map.mp member
  exact ⟨(ok.1 row original).1, (ok.1 row original).2.1⟩

private theorem valid_dictRows {k v : IntTy} {xs : IntDict.Entries}
    (valid : ∀ p ∈ xs, k.InRange p.1 ∧ v.InRange p.2) (size : IntTy.i64.InRange xs.length) :
    Ty.ok (dictRows k v) (IntDict.toFields xs) := by
  refine ⟨?_, by simpa using size⟩
  intro row member
  obtain ⟨p, original, rfl⟩ := List.mem_map.mp member
  exact ⟨(valid p original).1, (valid p original).2, trivial⟩

abbrev dictFields (k v : IntTy) :=
  Fields.one (View.list (View.tuple (Fields.cons (View.int k) (Fields.one (View.int v)))))

theorem dictCell_to_typed {k v : IntTy} {h : Heap} {r tag : Nat} {xs : IntDict.Entries}
    (cell : IsMut h r tag (dictFields k v) xs) :
    h[r]? = some (.mut tag (Ty.encs [dictRows k v] (IntDict.toFields xs, ()))) ∧
      Ty.ok (dictRows k v) (IntDict.toFields xs) := by
  have heap : h[r]? = some (.mut tag [IntDict.encode k v xs]) := cell.1
  constructor
  · simpa only [Ty.encs, encode_dictRows, IntDict.ofFields_toFields] using heap
  · exact valid_dictRows (fun p hp => cell.2.1 p hp) cell.2.2

theorem dictCell_rows {k v : IntTy} {h : Heap} {r tag : Nat} {xs : IntDict.Entries}
    (cell : IsMut h r tag (dictFields k v) xs) :
    ∃ rows : (dictRows k v).M, xs = IntDict.ofFields rows ∧
      h[r]? = some (.mut tag (Ty.encs [dictRows k v] (rows, ()))) ∧ Ty.ok (dictRows k v) rows :=
  ⟨IntDict.toFields xs, (IntDict.ofFields_toFields xs).symm, dictCell_to_typed cell⟩

theorem dictCell_unique {k v : IntTy} {h : Heap} {r tag tag' : Nat} {x y : Ty.Ms [dictRows k v]}
    (a : h[r]? = some (.mut tag (Ty.encs [dictRows k v] x)))
    (b : h[r]? = some (.mut tag' (Ty.encs [dictRows k v] y))) : x = y := by
  rw [a] at b
  simp only [Option.some.injEq, Obj.mut.injEq] at b
  exact Ty.encs_inj _ x y b.2

theorem dictCell_frame {k v : IntTy} {h h' : Heap} {mods : List Nat} {r tag tag' : Nat}
    {x y : Ty.Ms [dictRows k v]} (F : Frame h h' mods) (hr : r ∉ mods)
    (a : h[r]? = some (.mut tag (Ty.encs [dictRows k v] x)))
    (b : h'[r]? = some (.mut tag' (Ty.encs [dictRows k v] y))) : x = y := by
  have inside : r < h.length := by
    rcases Nat.lt_or_ge r h.length with lt | ge
    · exact lt
    · rw [List.getElem?_eq_none ge] at a
      cases a
  rw [F.2 r inside hr] at b
  exact dictCell_unique a b

theorem dictCell_from_typed {k v : IntTy} {h : Heap} {w : Value} {tag : Nat}
    {rows : Ty.Ms [dictRows k v]} (cell : Ty.Holds h (.mstruct tag [dictRows k v]) w rows) :
    ∃ r, w = .ref r ∧ h[r]? = some (.mut tag ((dictFields k v).encs (IntDict.ofFields rows.1))) ∧
      (dictFields k v).ok (IntDict.ofFields rows.1) := by
  obtain ⟨r, rfl, heap, valid, _⟩ := cell
  refine ⟨r, rfl, ?_, dictRows_valid valid, ?_⟩
  · change h[r]? = some (.mut tag [IntDict.encode k v (IntDict.ofFields rows.1)])
    simpa only [Ty.encs, encode_dictRows] using heap
  · simpa using valid.2

theorem symDict_sound {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop}
    {vs : List SVal} {ws : List Value} (op : DictOp) (k v : IntTy) (rep : St.Rep c st env h)
    (encoded : SVal.Encs st.objs vs ws) (obligation : (symDict op k v vs st).run K) :
    SymOk c st env K (Prim.dict op k v ws h) := by
  unfold symDict at obligation
  split at obligation
  · rename_i args converted
    have typed := Ty.ofSValP_sound (.tuple (dictArgs k v op)) (v := .tuple vs) converted (.tuple encoded)
    obtain ⟨rfl, valid⟩ : ws = Ty.encs (dictArgs k v op) args ∧ Ty.oks (dictArgs k v op) args :=
      ⟨Value.tuple.inj typed.1, typed.2⟩
    cases op with
    | empty =>
      apply SymOk.pure rep (.val (t := dictRows k v) (x := []) ⟨by simp, show IntTy.i64.InRange 0 by decide⟩) obligation
    | size =>
      obtain ⟨rows, _⟩ := args
      change SymOk _ _ _ _ (Prim.dict .size k v [Ty.enc (dictRows k v) rows] h)
      simp [encode_dictRows, Prim.dict, IntDict.apply, withHeap]
      exact SymOk.pure rep (.int valid.1.2) obligation
    | has =>
      obtain ⟨rows, key, _⟩ := args
      change SymOk _ _ _ _ (Prim.dict .has k v [Ty.enc (dictRows k v) rows, .int k key] h)
      simp [encode_dictRows, Prim.dict, IntDict.apply, IntDict.integer, withHeap]
      exact SymOk.pure rep (.prop Iff.rfl) obligation
    | get =>
      obtain ⟨rows, key, _⟩ := args
      let xs := IntDict.ofFields rows
      obtain ⟨present, next⟩ : IntDict.has xs key = true ∧ K (.int v (IntDict.get xs key 0)) st := obligation
      obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp present
      have inRange := (dictRows_valid valid.1 (key, value) (IntDict.mem_of_lookup found)).2
      change SymOk _ _ _ _ (Prim.dict .get k v [Ty.enc (dictRows k v) rows, .int k key] h)
      have read : IntDict.get xs key 0 = value := by simp [IntDict.get, found]
      rw [read] at next
      change IntDict.lookup key (IntDict.ofFields rows) = some value at found
      simp [encode_dictRows, Prim.dict, IntDict.apply, IntDict.integer, withHeap, found]
      exact SymOk.pure rep (.int inRange) next
    | getDefault =>
      obtain ⟨rows, key, fallback, _⟩ := args
      change SymOk _ _ _ _ (Prim.dict .getDefault k v [Ty.enc (dictRows k v) rows, .int k key, .int v fallback] h)
      simp [encode_dictRows, Prim.dict, IntDict.apply, IntDict.integer, withHeap]
      have inRange := IntDict.get_inRange (fun p member => (dictRows_valid valid.1 p member).2) key valid.2.2.1
      exact SymOk.pure rep (.int inRange) obligation
    | put =>
      obtain ⟨rows, key, value, _⟩ := args
      let xs := IntDict.put (IntDict.ofFields rows) key value
      obtain ⟨room, size, next⟩ :
          (IntDict.has (IntDict.ofFields rows) key = true ∨ rows.length < IntDict.insertLimit k v) ∧
          IntTy.i64.InRange xs.length ∧ K (.val (dictRows k v) (IntDict.toFields xs)) st := obligation
      have inRange := IntDict.forall_put ⟨valid.2.1, valid.2.2.1⟩ _ (dictRows_valid valid.1)
      have result := SymOk.pure rep (.val (valid_dictRows inRange size)) next
      change SymOk _ _ _ _ (Prim.dict .put k v [Ty.enc (dictRows k v) rows, .int k key, .int v value] h)
      simp only [encode_dictRows, IntDict.ofFields_toFields] at result
      have fits := size
      simp only [xs, IntDict.length_put, IntDict.length_ofFields] at fits
      simpa [encode_dictRows, Prim.dict, IntDict.apply, IntDict.integer, withHeap, guard, room, fits, xs] using result
  · exact obligation.elim

end Vjl.Logic
