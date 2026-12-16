/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.IntDict

namespace Vjl.IntDict

def ofFields (xs : List (Int × Int × Unit)) : Entries := xs.map fun row => (row.1, row.2.1)

def toFields (xs : Entries) : List (Int × Int × Unit) := xs.map fun row => (row.1, row.2, ())

@[simp] theorem ofFields_nil : ofFields [] = [] := rfl

@[simp] theorem has_empty (key : Int) : has [] key = false := rfl

@[simp] theorem get_empty (key fallback : Int) : get [] key fallback = fallback := rfl

@[simp] theorem ofFields_toFields (xs : Entries) : ofFields (toFields xs) = xs := by
  simp [ofFields, toFields, Function.comp_def]

@[simp] theorem toFields_ofFields (rows : List (Int × Int × Unit)) : toFields (ofFields rows) = rows := by
  simp [ofFields, toFields, Function.comp_def]

theorem insertLimit_eq (k v : IntTy) :
    insertLimit k v = 2 ^ 56 / ((if k.bits ≤ v.bits then v.bits else k.bits) / 8) := by
  simp only [insertLimit, Nat.max_def]

@[simp] theorem length_ofFields (xs : List (Int × Int × Unit)) : (ofFields xs).length = xs.length := by
  simp [ofFields]

@[simp] theorem length_toFields (xs : Entries) : (toFields xs).length = xs.length := by
  simp [toFields]

@[simp] theorem decode_encode (k v : IntTy) (xs : Entries) : decode k v (encode k v xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons row rest ih =>
    simp [decode, encode] at ih
    simp [decode, encode, decodePair, List.mapM_cons, ih]

theorem mem_of_lookup {key value : Int} {xs : Entries} (found : lookup key xs = some value) :
    (key, value) ∈ xs := by
  induction xs with
  | nil => cases found
  | cons row rest ih =>
    obtain ⟨k, v⟩ := row
    by_cases same : key = k
    · subst k
      simp [lookup] at found
      subst v
      exact List.Mem.head ..
    · exact List.Mem.tail _ (ih (by simpa [lookup, same] using found))

theorem get_inRange {t : IntTy} {xs : Entries} (valid : ∀ row ∈ xs, t.InRange row.2)
    (key : Int) {fallback : Int} (defaultValid : t.InRange fallback) : t.InRange (get xs key fallback) := by
  cases found : lookup key xs with
  | none => simpa [get, found] using defaultValid
  | some value => simpa [get, found] using valid (key, value) (mem_of_lookup found)

theorem get_ofFields_inRange {t : IntTy} {rows : List (Int × Int × Unit)} (valid : ∀ row ∈ rows, t.InRange row.2.1)
    (key : Int) {fallback : Int} (defaultValid : t.InRange fallback) :
    t.InRange (get (ofFields rows) key fallback) := by
  refine get_inRange (fun row member => ?_) key defaultValid
  obtain ⟨x, original, rfl⟩ := List.mem_map.mp member
  exact valid x original

private theorem lookup_insert (key value query : Int) (xs : Entries) (missing : lookup key xs = none) :
    lookup query (insert key value xs) = if query = key then some value else lookup query xs := by
  induction xs with
  | nil => simp [insert, lookup]
  | cons row rest ih =>
    obtain ⟨k, v⟩ := row
    have unequal : key ≠ k := by intro eq; simp [lookup, eq] at missing
    have absent : lookup key rest = none := by simpa [lookup, unequal] using missing
    by_cases before : key < k
    · simp [insert, before, lookup]
    · by_cases present : query = k
      · subst query
        simp [insert, before, lookup, Ne.symm unequal]
      · simp [insert, before, lookup, present, ih absent]

private theorem lookup_replaced (key value query : Int) (xs : Entries) :
    lookup query (xs.map fun (k, v) => (k, if key = k then value else v)) =
      (lookup query xs).map fun v => if key = query then value else v := by
  induction xs with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨k, v⟩ := row
    by_cases h : query = k <;> simp_all [lookup]

@[simp] theorem lookup_put (xs : Entries) (key value query : Int) :
    lookup query (put xs key value) = if query = key then some value else lookup query xs := by
  unfold put
  split
  · rename_i present
    rw [lookup_replaced]
    by_cases same : query = key
    · subst query
      cases found : lookup key xs <;> simp_all [has]
    · cases lookup query xs <;> simp [same, Ne.symm same]
  · rename_i absent
    exact lookup_insert key value query xs (by simpa [has] using absent)

@[simp] theorem has_put (xs : Entries) (key value query : Int) :
    has (put xs key value) query = if query = key then true else has xs query := by
  by_cases same : query = key <;> simp [has, same]

@[simp] theorem get_put (xs : Entries) (key value query fallback : Int) :
    get (put xs key value) query fallback = if query = key then value else get xs query fallback := by
  by_cases same : query = key <;> simp [get, same]

theorem get_of_missing {xs : Entries} {key : Int} (absent : has xs key = false) (fallback : Int) :
    get xs key fallback = fallback := by
  cases found : lookup key xs <;> simp_all [has, get]

private theorem length_insert (key value : Int) (xs : Entries) : (insert key value xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons row rest ih => obtain ⟨k, v⟩ := row; simp [insert]; split <;> simp [ih]

@[simp] theorem length_put (xs : Entries) (key value : Int) :
    (put xs key value).length = if has xs key then xs.length else xs.length + 1 := by
  unfold put
  split <;> simp [length_insert]

private theorem forall_insert {P : Int × Int → Prop} {key value : Int} (item : P (key, value))
    (xs : Entries) (old : ∀ row ∈ xs, P row) : ∀ row ∈ insert key value xs, P row := by
  induction xs with
  | nil => simpa [insert] using item
  | cons row rest ih =>
    obtain ⟨k, v⟩ := row
    rw [List.forall_mem_cons] at old
    simp only [insert]
    split
    · exact List.forall_mem_cons.mpr ⟨item, List.forall_mem_cons.mpr old⟩
    · exact List.forall_mem_cons.mpr ⟨old.1, ih old.2⟩

theorem forall_put {P : Int × Int → Prop} {key value : Int} (item : P (key, value))
    (xs : Entries) (old : ∀ row ∈ xs, P row) : ∀ row ∈ put xs key value, P row := by
  unfold put
  split
  · intro row member
    obtain ⟨⟨k, v⟩, original, rfl⟩ := List.mem_map.mp member
    by_cases same : key = k
    · subst k; simpa using item
    · simpa [same] using old (k, v) original
  · exact forall_insert item xs old

end Vjl.IntDict
