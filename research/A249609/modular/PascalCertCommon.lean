import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
namespace PascalCertCommon

/-- Appending a padded binary word adds its number of one-bits. -/
lemma count_ones_append (x w c : ℕ) (hc : c < 2^w) :
    (Nat.digits 2 (x * 2^w + c)).count 1 =
      (Nat.digits 2 x).count 1 + (Nat.digits 2 c).count 1 := by
  let ones (n : ℕ) := (Nat.digits 2 n).count 1
  change ones (x * 2^w + c) = ones x + ones c
  have hlen : (Nat.digits 2 c).length ≤ w := (Nat.digits_length_le_iff (by decide : 1 < 2) _).mpr hc
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (m := x) (n := c)
    (k := w - (Nat.digits 2 c).length) (by decide)
  by_cases hx : x = 0
  · simp [hx, ones]
  have e := h (Nat.pos_of_ne_zero hx)
  rw [show (Nat.digits 2 c).length + (w - (Nat.digits 2 c).length) = w by omega] at e
  unfold ones
  rw [show x * 2 ^ w + c = c + 2^w*x by ring, ← e]
  simp [List.count_replicate, Nat.add_comm]


end PascalCertCommon
