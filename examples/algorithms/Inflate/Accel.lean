import Inflate.Top

open Vjl Vjl.Logic

namespace Inflate

theorem lzc_periodic (X : List Int) (d : Int) (A : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ X.length) :
    ∀ m : Nat, (m : Int) < A →
      (lzc X d A)⟦(X.length : Int) + 1 + m⟧ = X⟦(X.length : Int) + 1 - d + (m : Int) % d⟧ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [lzc_get X d A hd1 hd2 _ (by lia) (by lia), if_neg (by lia)]
    by_cases hmd : (m : Int) < d
    · rw [lzc_idx_prefix X d A 0 (by lia) _ (by lia) (by lia), Int.emod_eq_of_lt (by lia) hmd]
      show X⟦_⟧ = X⟦_⟧
      congr 1
      lia
    · have h := ih (m - d.toNat) (by lia) (by lia)
      rw [show (X.length : Int) + 1 + (m : Int) - d = (X.length : Int) + 1 + ((m - d.toNat : Nat) : Int) by lia, h]
      congr 1
      rw [show ((m - d.toNat : Nat) : Int) = (m : Int) - d by lia, Int.sub_emod_right]

theorem copy_stride (buf X : List Int) (o op d v : Int) (a : Nat)
    (hX : (X.length : Int) = op - 1) (ha : (a : Int) = o - op) (hp : (a : Int) % d = 0)
    (hop : 1 ≤ op) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) (hdo : d ≤ op - 1) (hfit : o + 7 ≤ buf.length)
    (hv : ∀ j : Nat, (j : Int) < d → v / 2 ^ (8 * j) % 256 = X⟦op - d + j⟧)
    (hpre : buf.take (o - 1).toNat = lzc X d a) :
    (store8 buf o v).take (o + d - 1).toNat = lzc X d (a + d.toNat) := by
  have hl := lzc_length X d (a + d.toNat)
  have hla := lzc_length X d a
  apply list_ext_idx
  · rw [List.length_take, store8_len, Nat.min_eq_left (by lia), hl]; lia
  · intro k h1 h2
    rw [List.length_take, store8_len, Nat.min_eq_left (by lia)] at h2
    rw [take_idx' _ _ _ (by lia) h1 (by lia), store8_idx _ _ _ _ (by lia) hfit h1]
    by_cases hk : o ≤ k
    · rw [if_pos ⟨hk, by lia⟩]
      obtain ⟨j, hj⟩ : ∃ j : Nat, k - o = j := ⟨(k - o).toNat, by lia⟩
      obtain ⟨m, hm⟩ : ∃ m : Nat, k - op = m := ⟨(k - op).toNat, by lia⟩
      rw [show (8 * (k - o)).toNat = 8 * j by lia, hv j (by lia),
        show k = (X.length : Int) + 1 + (m : Int) by lia, lzc_periodic X d _ hd1 (by lia) m (by lia)]
      congr 1
      have : (m : Int) % d = j := by
        rw [show (m : Int) = (a : Int) + j by lia, Int.add_emod, hp, zero_add, Int.emod_emod_of_dvd _ (dvd_refl d),
          Int.emod_eq_of_lt (by lia) (by lia)]
      rw [this]; lia
    · rw [if_neg (by lia)]
      have e1 : buf⟦k⟧ = (buf.take (o - 1).toNat)⟦k⟧ := (take_idx' _ _ _ (by lia) h1 (by lia)).symm
      rw [e1, hpre, lzc_idx_prefix X d (a + d.toNat) a (by lia) _ h1 (by lia)]

structure CopyWide (buf old_buf : List Int) (op dist len stop o : Int) : Prop where
  len_eq : buf.length = old_buf.length
  far : 8 ≤ dist
  fits : stop + 15 ≤ buf.length
  low : op + 16 ≤ o
  high : o ≤ stop + 15
  aligned : (o - op) % 8 = 0
  prefix_eq : buf.take (o - 1).toNat = lzc (old_buf.take (op - 1).toNat) dist (o - op).toNat

structure CopyStride (buf old_buf : List Int) (op dist len v stop o : Int) : Prop where
  len_eq : buf.length = old_buf.length
  two : 2 ≤ dist
  short : dist < 8
  fits : stop + 7 ≤ buf.length
  val : ∀ j : Nat, (j : Int) < dist → v / 2 ^ (8 * j) % 256 = (old_buf.take (op - 1).toNat)⟦op - dist + j⟧
  low : op ≤ o
  high : o ≤ stop + dist
  period : (o - op) % dist = 0
  prefix_eq : buf.take (o - 1).toNat = lzc (old_buf.take (op - 1).toNat) dist (o - op).toNat

def fLit (e : Int) : Int := 1125899906842624 + 16777216 + e / 65536 % 256 * 65536 + e % 32 * 257

def fLen (e : Int) : Int := e / 65536 * 1099511627776 + e / 1024 % 32 * 65536 + 49152 + e % 32

def fG (dt : List Int) (e t : Int) : Int := dt⟦t / 2 ^ (e % 32 + e / 1024 % 32).toNat % 256 + 1⟧

abbrev fOk (e g : Int) : Prop :=
  g % 32 ≠ 0 ∧ g / 256 % 4 ≠ 3 ∧ e % 32 + e / 1024 % 32 + g % 32 ≤ 11 ∧
    e % 32 + e / 1024 % 32 + g % 32 + g / 1024 % 32 ≤ 22

def fLD (e g t : Int) : Int :=
  g / 65536 * 1099511627776 + (e / 65536 + t / 2 ^ (e % 32).toNat % 2 ^ (e / 1024 % 32).toNat) * 33554432 +
    ((e % 32 + e / 1024 % 32 + g % 32) * 257 + g / 1024 % 32)

def fuseU (lt dt : List Int) (t : Int) : Int :=
  if lt⟦t + 1⟧ % 32 = 0 then 32768
  else if lt⟦t + 1⟧ / 256 % 256 = 0 then fLit lt⟦t + 1⟧
  else if lt⟦t + 1⟧ / 256 % 4 = 1 then
    (if fOk lt⟦t + 1⟧ (fG dt lt⟦t + 1⟧ t) then fLD lt⟦t + 1⟧ (fG dt lt⟦t + 1⟧ t) t else fLen lt⟦t + 1⟧)
  else lt⟦t + 1⟧ % 32 + 32768

structure RunLoop (buf old_buf : List Int) (nin ip0 cnt0 op0 bb ip cnt op hdr e ilim olim : Int) (fast : List Int) :
    Prop where
  inv : BlockLoop buf old_buf nin ip0 cnt0 op0 bb ip cnt op hdr buf.length
  ilim_eq : ilim = nin - 48
  olim_eq : olim = buf.length - 640
  cnt56 : 56 ≤ cnt
  ip_hi : ip ≤ nin - 41
  op_lo : nin + 1025 ≤ op
  op_hi : op ≤ olim
  pre : e = fast⟦(bb.toNat % 2048 : Int) + 1⟧

def fuseE (e : Int) (dt : List Int) (t : Int) : Int :=
  if e % 32 = 0 then 32768
  else if e / 256 % 256 = 0 then fLit e
  else if e / 256 % 4 = 1 then (if fOk e (fG dt e t) then fLD e (fG dt e t) t else fLen e)
  else e % 32 + 32768

theorem fuseU_eq (lt dt : List Int) (t : Int) : fuseU lt dt t = fuseE lt⟦t + 1⟧ dt t := rfl

def dD (g : Int) : Int := g / 65536 * 1099511627776 + g % 32 * 257 + g / 1024 % 32

def dE (g : Int) : Int :=
  if g % 32 ≠ 0 ∧ g / 256 % 4 ≠ 3 then (if 11 < g / 1024 % 32 then g % 32 + g / 1024 % 32 - 11 else g % 32) else 99

structure DPrep (dd ee dt : List Int) : Prop where
  dd_len : (dd.length : Int) = 256
  ee_len : (ee.length : Int) = 256
  dt_len : (dt.length : Int) = 256
  dd_eq : ∀ k : Nat, (k : Int) < 256 → dd⟦(k : Int) + 1⟧ = dD dt⟦(k : Int) + 1⟧
  ee_eq : ∀ k : Nat, (k : Int) < 256 → ee⟦(k : Int) + 1⟧ = dE dt⟦(k : Int) + 1⟧

structure DPrepLoop (dd ee dt : List Int) (k : Int) : Prop where
  dd_len : (dd.length : Int) = 256
  ee_len : (ee.length : Int) = 256
  dt_len : (dt.length : Int) = 256
  low : 0 ≤ k
  high : k ≤ 256
  dd_eq : ∀ j : Nat, (j : Int) < k → dd⟦(j : Int) + 1⟧ = dD dt⟦(j : Int) + 1⟧
  ee_eq : ∀ j : Nat, (j : Int) < k → ee⟦(j : Int) + 1⟧ = dE dt⟦(j : Int) + 1⟧

def fuseF (e : Int) (dd ee : List Int) (t : Int) : Int :=
  if e % 32 = 0 then 32768
  else if e / 256 % 4 = 1 then
    (if ee⟦t / 2 ^ (e % 32).toNat / 2 ^ (e / 1024 % 32).toNat % 256 + 1⟧ ≤ 11 - e % 32 - e / 1024 % 32 then
      dd⟦t / 2 ^ (e % 32).toNat / 2 ^ (e / 1024 % 32).toNat % 256 + 1⟧ +
        (e / 65536 * 33554432 + (e % 32 + e / 1024 % 32) * 257) +
        t / 2 ^ (e % 32).toNat % 2 ^ (e / 1024 % 32).toNat * 33554432
    else fLen e)
  else if e / 256 % 256 = 0 then fLit e else e % 32 + 32768

def fuseD (tab dd ee : List Int) (t : Int) : Int := fuseF tab⟦t + 1⟧ dd ee t

structure DPrepB (dd ee : List Int) : Prop where
  dd_len : (dd.length : Int) = 256
  ee_len : (ee.length : Int) = 256
  dd_lt : ∀ k : Nat, (k : Int) < 256 → dd⟦(k : Int) + 1⟧ < 2 ^ 57

structure LtZero (tab fast : List Int) (size j tb : Int) : Prop where
  base : TabZero tab size j tb
  flen : (fast.length : Int) = 2048
  fzero : ∀ t, 0 ≤ t → t < j → fast⟦t + 1⟧ = 32768

structure WithFast (P : Prop) (tab fast dd ee : List Int) : Prop where
  base : P
  flen : (fast.length : Int) = 2048
  fmir : ∀ t : Nat, (t : Int) < 2048 → fast⟦(t : Int) + 1⟧ = fuseD tab dd ee t

structure LtFill (count sorted tab fast dd ee : List Int) (kind tb size code idx l c e j i : Int) : Prop where
  base : TabFill count sorted tab kind tb size code idx l c e j
  flen : (fast.length : Int) = 2048
  fmir : ∀ t : Nat, (t : Int) < 2048 → fast⟦(t : Int) + 1⟧ = fuseD tab dd ee t
  i_low : 0 ≤ i
  i_eq : j = codeOf code.toNat l.toNat + i * 2 ^ l.toNat
  el : e % 32 = l

end Inflate
