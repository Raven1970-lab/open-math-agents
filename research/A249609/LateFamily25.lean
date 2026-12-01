import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
namespace OeisA249609
def isEvil (k : ℕ) : Bool := (Nat.digits 2 k).count 1 % 2 == 0
end OeisA249609
namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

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

set_option maxHeartbeats 2000000 in
lemma periodic_column {a k t d z l : ℕ} {ds : List (Bool × ℕ)}
    (ht : t ≤ a) (hd : 0 < d) (hm : 2^l%d=1%d) (hc : ∀ s ∈ ds, s.2 < 2^t)
    (hw : ∀ w : ℕ, ds.foldr (fun s v => (v * 2^w + (if s.1 then 2^w-1 else 0)) * 2^t + s.2) 0 =
      (2^(w+t)).descFactorial k) (hf : k.factorial = d * 2^z) :
    OeisA249609.isEvil ((2 ^ (a)).choose k) = true ↔
      (Nat.digits 2 ((2 ^ ((a-t)%(l+l)+t)).descFactorial k / d)).count 1 % 2 = 0 := by
  let ones (x : ℕ) : ℕ := (Nat.digits 2 x).count 1
  have ones_join (x w c : ℕ) (hc : c < 2^w) :
      ones (x * 2^w + c) = ones x + ones c := count_ones_append x w c hc

  let state (d x : ℕ) : ℕ × ℕ := (x%d, ones (x/d)%2)

  have state_join {d : ℕ} (hd : 0 < d) (x w c : ℕ) (hc : c < 2^w) :
      state d (x*2^w+c) =
        let v := x%d * 2^w+c
        (v%d, ((state d x).2 + ones (v/d))%2) := by
    have he : x*2^w+c = (x%d * 2^w+c) + (x/d * 2^w)*d := by
      calc
        x*2^w+c = (x%d+d*(x/d))*2^w+c := by rw [Nat.mod_add_div]
        _ = _ := by ring
    have hv : (x%d * 2^w+c)/d < 2^w := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      have h := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt (Nat.mod_lt x hd))
      rw [Nat.succ_mul] at h
      nlinarith only [h,hc]
    unfold state
    rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd,
        Nat.add_comm ((x % d * 2 ^ w + c) / d), ones_join _ _ _ hv]
    simp [Nat.add_mod]

  have state_join_eq {d x y : ℕ} (hd : 0 < d) (he : state d x = state d y)
      (w c : ℕ) (hc : c < 2^w) : state d (x*2^w+c) = state d (y*2^w+c) := by
    have hr : x%d = y%d := congrArg Prod.fst he
    rw [state_join hd x w c hc, state_join hd y w c hc, he, hr]

  let fill (b : Bool) (w : ℕ) : ℕ := if b then 2^w-1 else 0

  have fill_lt (b : Bool) (w : ℕ) : fill b w < 2^w := by
    have : 0 < 2^w := by positivity
    cases b <;> simp [fill]

  have fill_add (b : Bool) (w u : ℕ) :
      fill b (w+u) = fill b w * 2^u + fill b u := by
    have hw : 0 < 2^w := by positivity
    have hu : 0 < 2^u := by positivity
    cases b
    · simp [fill]
    simp only [fill, if_true, pow_add]
    have e := Nat.sub_add_cancel (show 1 ≤ 2^w by omega)
    have e' := Nat.sub_add_cancel (show 1 ≤ 2^u by omega)
    have hh := congrArg (· * 2^u) e
    simp only [Nat.add_mul, Nat.one_mul] at hh
    omega

  have state_repeat {d l : ℕ} (hd : 0 < d) (hmod : 2^l % d = 1 % d)
      (x : ℕ) (b : Bool) : state d (x*2^(l+l) + fill b (l+l)) = state d x := by
    let c := fill b l
    have hc := fill_lt b l
    have hdiv : d ∣ 2^l-1 :=
      (Nat.modEq_iff_dvd' (show 1 ≤ 2^l by exact Nat.one_le_two_pow)).mp hmod.symm
    have hz : c%d = 0 := by cases b <;> simp [c, fill, Nat.mod_eq_zero_of_dvd hdiv]
    have hrem (y : ℕ) : (y*2^l+c)%d = y%d := by
      rw [Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod, Nat.mul_mod, hmod, ← Nat.mul_mod, Nat.mul_one]
    rw [fill_add, pow_add]
    change state d (x*(2^l*2^l)+(c*2^l+c)) = _
    rw [show x*(2^l*2^l)+(c*2^l+c) = (x*2^l+c)*2^l+c by ring]
    rw [state_join hd _ _ _ hc, hrem x, state_join hd _ _ _ hc]
    dsimp only
    rw [hrem (x%d), Nat.mod_mod]
    unfold state
    congr 1
    omega


  let word (w t : ℕ) (ds : List (Bool × ℕ)) : ℕ :=
    ds.foldr (fun s v => (v * 2^w + fill s.1 w) * 2^t + s.2) 0

  have word_period {d l : ℕ} (hd : 0 < d) (hm : 2^l%d=1%d) (w t : ℕ)
      (ds : List (Bool × ℕ)) (hc : ∀ s ∈ ds, s.2 < 2^t) :
      state d (word (w+(l+l)) t ds) = state d (word w t ds) := by
    induction ds with
    | nil => rfl
    | cons s ds ih =>
      obtain ⟨b,c⟩ := s
      have hsmall : c < 2 ^ t := hc (b,c) (by simp)
      have he := ih (fun s hs => hc s (by simp [hs]))
      change state d ((word (w+(l+l)) t ds * 2^(w+(l+l))+fill b (w+(l+l)))*2^t+c) =
        state d ((word w t ds*2^w+fill b w)*2^t+c)
      apply state_join_eq hd _ t c hsmall
      rw [fill_add b w (l+l), pow_add]
      rw [show word (w+(l+l)) t ds*(2^w*2^(l+l))+
            (fill b w*2^(l+l)+fill b (l+l)) =
          (word (w+(l+l)) t ds * 2^w+fill b w)*2^(l+l)+fill b (l+l) by ring]
      rw [state_repeat hd hm]
      exact state_join_eq hd he w _ (fill_lt b w)

  have word_mod {d l : ℕ} (hd : 0 < d) (hm : 2^l%d=1%d) (w t : ℕ)
      (ds : List (Bool × ℕ)) (hc : ∀ s ∈ ds, s.2 < 2^t) :
      state d (word w t ds) = state d (word (w%(l+l)) t ds) := by
    have per (x q : ℕ) : state d (word (x+(l+l)*q) t ds) = state d (word x t ds) := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, word_period hd hm, ih]
        exact hc
    conv_lhs => rw [← Nat.mod_add_div w (l+l)]
    exact per _ _



  have ones_scaled (v n : ℕ) : ones (2^v * n) = ones n := by
    simpa only [Nat.mul_comm n, Nat.add_zero, show ones 0 = 0 by rfl] using
      ones_join n v 0 (by positivity)

  have column {a k t d z l : ℕ} {ds : List (Bool × ℕ)} (ht : t ≤ a)
      (hd : 0 < d) (hm : 2^l%d=1%d) (hc : ∀ s ∈ ds, s.2 < 2^t)
      (hword : ∀ w, word w t ds = (2^(w+t)).descFactorial k)
      (hfac : k.factorial = d * 2^z) :
      OeisA249609.isEvil ((2^a).choose k) = true ↔
        (state d (word ((a-t)%(l+l)) t ds)).2 = 0 := by
    rw [← word_mod hd hm (a-t) t ds hc, hword, Nat.sub_add_cancel ht,
        Nat.descFactorial_eq_factorial_mul_choose, hfac, Nat.mul_assoc]
    change (ones ((2^a).choose k) % 2 == 0) = true ↔
      ones (d * (2^z * (2^a).choose k) / d) % 2 = 0
    rw [Nat.mul_div_cancel_left _ hd, ones_scaled, beq_iff_eq]
  have he := column ht hd hm hc hw hf
  change _ ↔ ones ((2^((a-t)%(l+l)+t)).descFactorial k /d)%2 = 0
  rw [← hw]
  exact he

lemma witness (a k : ℕ) (hk : 1 ≤ k) (hb : k ≤ 2^a)
    (he : OeisA249609.isEvil ((2^a).choose k) = true) :
    ∃ j ∈ List.range' 1 (2 ^ a), OeisA249609.isEvil ((2^a).choose j) = true := by
  refine ⟨k, List.mem_range'.2 ⟨k-1, by omega, ?_⟩, he⟩
  simp
  omega


end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1
namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
def H1 : Prop := ∀ q : ℕ, q % 9450 = 461 → ∃ k ∈ List.range' 1 (2 ^ (3240*q+2705)), OeisA249609.isEvil ((2 ^ (3240*q+2705)).choose k) = true
end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1


namespace PascalLateDigit
open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private def wt (n : ℕ) := (Nat.digits 2 n).count 1

private lemma half (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  have h := count_ones_append (n / 2) 1 (n % 2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at h
  change wt n = wt (n / 2) + wt (n % 2) at h
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;> rw [e] <;> rfl

private lemma xorParity (a b : ℕ) : wt (a ^^^ b) % 2 = (wt a + wt b) % 2 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hn : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst_vars; rfl
    have hh := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := half a
    have hb := half b
    have hab := half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hm := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private def stepPlain (d base digit : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  let v := state.1 * base + digit
  (v % d, (state.2 + wt (v / d) % 2) % 2)

private theorem stepPlain_spec (d k chunk n : ℕ) (hd : 0 < d) (hc : chunk < 2 ^ k) :
    stepPlain d (2 ^ k) chunk (n % d, wt (n / d) % 2) =
      ((n * 2 ^ k + chunk) % d, wt ((n * 2 ^ k + chunk) / d) % 2) := by
  simp only [stepPlain]
  have h1 : (n % d * 2 ^ k + chunk) % d = (n * 2 ^ k + chunk) % d := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have hdiv : (n * 2 ^ k + chunk) / d = (n / d) * 2 ^ k + (n % d * 2 ^ k + chunk) / d := by
    have hsplit : n * 2 ^ k + chunk = d * (n / d * 2 ^ k) + (n % d * 2 ^ k + chunk) := by
      have := Nat.div_add_mod n d
      nlinarith
    rw [hsplit, Nat.mul_add_div hd]
  have hlt : (n % d * 2 ^ k + chunk) / d < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have hmod : n % d + 1 ≤ d := Nat.mod_lt n hd
    nlinarith
  have hwt := count_ones_append (n / d) k ((n % d * 2 ^ k + chunk) / d) hlt
  change wt ((n / d) * 2 ^ k + (n % d * 2 ^ k + chunk) / d) =
    wt (n / d) + wt ((n % d * 2 ^ k + chunk) / d) at hwt
  rw [h1, hdiv, hwt]
  ext
  · rfl
  · omega


private def bitsParity : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | h + 1, n =>
    let w := 8 * 2^h
    bitsParity h ((n >>> w) ^^^ (n &&& ((1 <<< w)-1)))

private theorem bitsParity_spec (h n : ℕ) : bitsParity h n = wt n % 2 := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [bitsParity, ih, xorParity, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    have hjoin := count_ones_append (n / 2^(8 * 2^h)) (8 * 2^h) (n % 2^(8 * 2^h))
      (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at hjoin
    exact congrArg (· % 2) hjoin.symm

private def fillBit (b : Bool) (e : ℕ) : ℕ := if b then 2^e-1 else 0

private theorem fill_lt (b : Bool) (e : ℕ) : fillBit b e < 2^e := by
  cases b <;> simp [fillBit]

private theorem fill_add (b : Bool) (e f : ℕ) :
    fillBit b (e+f) = fillBit b e * 2^f + fillBit b f := by
  cases b
  · simp [fillBit]
  · simp only [fillBit, if_true, pow_add]
    have he := Nat.one_le_two_pow (n := e)
    have hf := Nat.one_le_two_pow (n := f)
    have hef : 1 ≤ 2^e * 2^f := Nat.mul_pos he hf
    zify [he, hf, hef]
    ring

private def val (b : Bool) (e r : ℕ) := r*2^e + fillBit b e
private def run (d : ℕ) (b : Bool) (e : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  stepPlain d (2^e) (fillBit b e) st

private theorem val_add (b : Bool) (e f r : ℕ) :
    val b (e+f) r = val b f (val b e r) := by
  simp only [val, pow_add, fill_add]
  ring

private theorem run_add (d : ℕ) (hd : 0 < d) (b : Bool) (e f : ℕ) (st : ℕ × ℕ) :
    run d b (e+f) st = run d b f (run d b e st) := by
  obtain ⟨r,p⟩ := st
  have hs := stepPlain_spec d f (fillBit b f) (val b e r) hd (fill_lt b f)
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  change (val b f ((val b e r)%d))%d = (val b f (val b e r))%d at h1
  change (wt ((val b e r)/d)%2 + wt ((val b f ((val b e r)%d))/d)%2)%2 =
    wt ((val b f (val b e r))/d)%2 at h2
  apply Prod.ext
  · change (val b (e+f) r)%d = (val b f ((val b e r)%d))%d
    rw [val_add, h1]
  · change (p + wt ((val b (e+f) r)/d)%2)%2 =
      ((p + wt ((val b e r)/d)%2)%2 + wt ((val b f ((val b e r)%d))/d)%2)%2
    rw [val_add]
    omega

private theorem run_zero (d : ℕ) (b : Bool) (r p : ℕ) (hr : r < d) (hp : p < 2) :
    run d b 0 (r,p) = (r,p) := by
  simp [run, stepPlain, fillBit, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hp, show wt 0 = 0 by rfl]

private theorem run_double (d : ℕ) (hd : 0 < d) (b : Bool) (l r p : ℕ)
    (hp : p < 2) (hret : val b l r % d = r) :
    run d b (l+l) (r,p) = (r,p) := by
  rw [run_add d hd]
  apply Prod.ext
  · change val b l (val b l r % d) % d = r
    simp only [hret]
  · change ((p + wt (val b l r / d)%2)%2 + wt (val b l (val b l r % d) / d)%2)%2 = p
    rw [hret]
    omega

private theorem run_reduce (d : ℕ) (hd : 0 < d) (b : Bool) (l r p e : ℕ)
    (hp : p < 2) (hret : val b l r % d = r) :
    run d b e (r,p) = run d b (e%(l+l)) (r,p) := by
  have hstep := run_double d hd b l r p hp hret
  have hper (m n : ℕ) : run d b ((l+l)*m + n) (r,p) = run d b n (r,p) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, show (l+l)*m+(l+l)+n = (l+l)+((l+l)*m+n) by omega,
        run_add d hd, hstep, ih]
  calc
    _ = run d b ((l+l)*(e/(l+l)) + e%(l+l)) (r,p) := by rw [Nat.div_add_mod]
    _ = _ := hper _ _

private def smallRun (d : ℕ) (b : Bool) (e level : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let v := (st.1 <<< e) + (if b then (1 <<< e)-1 else 0)
  (v % d, (st.2 + bitsParity level (v/d))%2)

private theorem smallRun_eq (d : ℕ) (b : Bool) (e h : ℕ) (st : ℕ × ℕ) :
    smallRun d b e h st = run d b e st := by
  simp only [smallRun, bitsParity_spec, Nat.shiftLeft_eq, one_mul, run, stepPlain, fillBit]

private theorem run_forward (d : ℕ) (hd : 0 < d) (b : Bool) (e l n h r p : ℕ)
    (rp : ℕ × ℕ) (hp : p < 2) (hret : val b l r % d = r) (hl : e%(l+l) = n)
    (hc : smallRun d b n h (r,p) = rp) : run d b e (r,p) = rp := by
  rw [run_reduce d hd _ l _ _ _ hp hret, hl, ← smallRun_eq d b n h, hc]

private theorem run_backward (d : ℕ) (hd : 0 < d) (b : Bool) (e l n h r p : ℕ)
    (rp : ℕ × ℕ) (hr : r < d) (hp : p < 2) (hret : val b l r % d = r)
    (hl : (n+e)%(l+l) = 0) (hc : smallRun d b n h (r,p) = rp) :
    run d b e rp = (r,p) := by
  rw [smallRun_eq] at hc
  calc
    _ = run d b e (run d b n (r,p)) := by rw [hc]
    _ = run d b (n+e) (r,p) := (run_add d hd b n e _).symm
    _ = run d b 0 (r,p) := by rw [run_reduce d hd _ l _ _ _ hp hret, hl]
    _ = _ := run_zero d b r p hr hp

private theorem val_ret (d l r : ℕ) (b : Bool) (u : ℕ)
    (h : 2^l % d = u) (hn : (r*u + if b then (u+d-1)%d else 0)%d = r)
    (hd : 0 < d) : val b l r % d = r := by
  have hpow : 2^l ≡ u [MOD d] := by
    show 2^l % d = u % d
    rw [← h, Nat.mod_mod]
  have hfill : fillBit b l % d = (if b then (u+d-1)%d else 0) := by
    cases b
    · simp [fillBit]
    · simp only [fillBit, if_true]
      have hpos : 0 < 2^l := by positivity
      have hsum : 2^l + d - 1 = (2^l-1) + d := by omega
      have hsum' : 2^l + d - 1 = 2^l + (d-1) := by omega
      calc
        (2^l-1)%d = (2^l + d - 1)%d := by rw [hsum, Nat.add_mod_right]
        _ = (u + d - 1)%d := by
          rw [hsum', show u+d-1 = u+(d-1) by omega]
          exact hpow.add_right (d-1)
  have hm : fillBit b l ≡ (if b then (u+d-1)%d else 0) [MOD d] := by
    show fillBit b l %d = _
    rw [hfill]
    cases b <;> simp
  exact Eq.trans ((hpow.mul_left r).add hm) hn

private theorem joinRun (d : ℕ) (b : Bool) (total m n : ℕ) (st mid out : ℕ × ℕ)
    (hd : 0 < d) (hm : m+n = total) (h : run d b m st = mid) (j : run d b n mid = out) :
    run d b total st = out := by rw [← hm, run_add d hd, h, j]

private def modPow (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m =>
    if (e + 1) % 2 = 0 then
      let h := modPow a ((e + 1) / 2) m
      (h * h) % m
    else
      (a * modPow a e m) % m
termination_by e _ => e

private theorem modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [modPow]
    | succ e =>
      unfold modPow
      split_ifs with he
      · rw [ih ((e + 1) / 2) (by omega), ← Nat.mul_mod, ← pow_add]
        congr 2; omega
      · rw [ih e (by omega), Nat.mul_mod_mod, ← pow_succ']

private def fullWord (d e : ℕ) (st : ℕ × ℕ) (s : Bool × ℕ) : ℕ × ℕ :=
  stepPlain d (2^192) s.2 (run d s.1 e st)

private theorem fullFold_spec (d e : ℕ) (hd : 0 < d) :
    ∀ (ls : List (Bool × ℕ)) (n : ℕ), (∀ s ∈ ls, s.2 < 2^192) →
    ls.foldl (fullWord d e) (n%d, wt (n/d)%2) =
      let m := ls.foldl (fun acc s => (acc * 2^e + fillBit s.1 e) * 2^192 + s.2) n
      (m%d, wt (m/d)%2)
  | [], _, _ => rfl
  | s :: ss, n, hh => by
    simp only [List.foldl_cons, fullWord, run]
    rw [stepPlain_spec d e _ n hd (fill_lt _ _),
      stepPlain_spec d 192 _ _ hd (hh _ (by simp))]
    exact fullFold_spec d e hd ss _ (fun t ht => hh t (by simp [ht]))

private theorem fullEval (d k r : ℕ) (ds : List (Bool × ℕ)) (hr : 192 ≤ r) (hd : 0 < d)
    (hs : ∀ s ∈ ds, s.2 < 2^192)
    (hf : ds.foldr (fun s n => (n * 2^(r-192) + fillBit s.1 (r-192)) * 2^192 + s.2) 0 =
      (2^r).descFactorial k) :
    (ds.reverse.foldl (fullWord d (r-192)) (0,0)).2 = wt ((2^r).descFactorial k / d)%2 := by
  have hh := fullFold_spec d (r-192) hd ds.reverse 0 (by simpa using hs)
  have hz : (0%d, wt (0/d)%2) = (0,0) := by simp [wt]
  simp only [hz, List.foldl_reverse] at hh
  have h := congrArg Prod.snd hh
  rw [List.foldl_reverse]
  simpa only [hf] using h
private def runMod (d : ℕ) (b : Bool) (e r : ℕ) : ℕ :=
  let u := modPow 2 e d
  (r*u + if b then (u+d-1)%d else 0)%d

private theorem runMod_ret (d : ℕ) (b : Bool) (l r : ℕ) (hd : 0<d)
    (h : runMod d b l r = r) : val b l r % d = r := by
  apply val_ret d l r b (modPow 2 l d) (modPow_eq 2 l d).symm h hd

private def level (n : ℕ) := (n-1).log2-2

private def chunks (d : ℕ) (b : Bool) (size : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n+1, st => chunks d b size n (smallRun d b size (level size) st)

private theorem chunks_spec (d : ℕ) (hd : 0<d) (b : Bool) (size m : ℕ)
    (st : ℕ × ℕ) (hv : st.1<d) (hp : st.2<2) :
    chunks d b size m st = run d b (size*m) st := by
  induction m generalizing st with
  | zero =>
    obtain ⟨r,p⟩ := st
    simpa [chunks] using (run_zero d b r p hv hp).symm
  | succ m ih =>
    rw [chunks, smallRun_eq, ih]
    · rw [Nat.mul_succ, Nat.add_comm (size*m) size, run_add d hd]
    · exact Nat.mod_lt _ hd
    · exact Nat.mod_lt _ (by decide : 0<2)

private def streamed (d : ℕ) (b : Bool) (n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let block := 8388608
  let v := chunks d b block (n/block) st
  smallRun d b (n%block) (level (n%block)) v

private theorem streamed_spec (d : ℕ) (hd : 0<d) (b : Bool) (n : ℕ)
    (st : ℕ × ℕ) (hv : st.1<d) (hp : st.2<2) :
    streamed d b n st = run d b n st := by
  unfold streamed
  rw [smallRun_eq, chunks_spec d hd _ _ _ _ hv hp, ← run_add d hd, Nat.div_add_mod]

private def unpack (z : ℕ) : ℕ × ℕ := (z/2,z%2)

private def highState (d e : ℕ) (s : Bool × ℕ) (st out : ℕ × ℕ) : ℕ × ℕ :=
  let r := runMod d s.1 e st.1
  let q := (r*2^192 + s.2)/d
  (r, (out.2 + bitsParity 4 q)%2)

private def suffix (d : ℕ) (s : Bool × ℕ) (hi : ℕ × ℕ) : ℕ × ℕ :=
  let n := hi.1*2^192+s.2
  (n%d, (hi.2+bitsParity 4 (n/d))%2)

private theorem suffix_eq (d : ℕ) (s : Bool × ℕ) (hi : ℕ × ℕ) :
    suffix d s hi = stepPlain d (2^192) s.2 hi := by
  simp only [suffix,stepPlain,bitsParity_spec]

private def wordOK (d e : ℕ) (s : Bool × ℕ) (st : ℕ × ℕ) (l : ℕ) (out : ℕ × ℕ) : Bool :=
  let hi := highState d e s st out
  let m := e%(l+l)
  decide (st.1<d ∧ st.2<2 ∧ hi.1<d ∧ hi.2<2) &&
    (suffix d s hi == out) &&
    (if m≤l then
      (runMod d s.1 l st.1 == st.1) && (streamed d s.1 m st == hi)
    else
      (runMod d s.1 l hi.1 == hi.1) && ((l+l-m+e)%(l+l) == 0) &&
        (streamed d s.1 (l+l-m) hi == st))

private theorem wordOK_sound (d e : ℕ) (hd : 0<d) (s : Bool × ℕ)
    (st : ℕ × ℕ) (l : ℕ) (out : ℕ × ℕ) (hw : wordOK d e s st l out = true) :
    fullWord d e st s = out := by
  let hi := highState d e s st out
  let m := e%(l+l)
  unfold wordOK at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨h1,h2,h3,h4⟩, hs⟩, hh⟩ := hw
  change suffix d s hi = out at hs
  rw [suffix_eq] at hs
  unfold fullWord
  suffices he : run d s.1 e st = hi by rw [he,hs]
  by_cases hdir : m≤l
  · rw [if_pos hdir] at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨hrt,hg⟩ := hh
    rw [streamed_spec _ hd _ _ _ h1 h2] at hg
    have hr := runMod_ret d _ _ _ hd hrt
    have ht := run_reduce d hd s.1 l st.1 st.2 e h2 hr
    exact ht.trans hg
  · rw [if_neg hdir] at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨hrt,hlen⟩,hg⟩ := hh
    change streamed d s.1 (l+l-m) hi = st at hg
    rw [streamed_spec _ hd _ _ _ h3 h4] at hg
    apply run_backward d hd s.1 e l (l+l-m) 0 hi.1 hi.2 st h3 h4 (runMod_ret _ _ _ _ hd hrt) hlen
    simpa only [smallRun_eq] using hg

private inductive Chain (d e : ℕ) : List (Bool × ℕ) → List (ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ → Prop
  | nil (st : ℕ × ℕ) : Chain d e [] [] st st
  | step {s ss l z zs st fin}
      (h : wordOK d e s st l (unpack z) = true)
      (rest : Chain d e ss zs (unpack z) fin) :
      Chain d e (s::ss) ((l,z)::zs) st fin

private theorem Chain.sound {d e : ℕ} (hd : 0<d) {ss cs st fin}
    (hc : Chain d e ss cs st fin) : ss.foldl (fullWord d e) st = fin := by
  induction hc with
  | nil => rfl
  | step h rest ih =>
    simp only [List.foldl_cons, wordOK_sound _ _ hd _ _ _ _ h, ih]
private structure Info where
  d : ℕ
  e : ℕ
  s : Bool × ℕ
  st : ℕ × ℕ
  ell : ℕ
  out : ℕ × ℕ
  mask : ℕ
  hiR : ℕ
  rs : List ℕ

private def hi (i : Info) : ℕ × ℕ :=
  let q := (i.hiR * 2^192 + i.s.2)/i.d
  (i.hiR, (i.out.2 + bitsParity 4 q)%2)
private def reduced (i : Info) := i.e%(i.ell+i.ell)
private def forward (i : Info) : Bool := decide (reduced i ≤ i.ell)
private def gap (i : Info) := if forward i then reduced i else i.ell+i.ell-reduced i
private def src (i : Info) := if forward i then i.st else hi i
private def dst (i : Info) := if forward i then hi i else i.st
private def off (i : Info) (t : ℕ) := min (gap i) (t*250000000)

private def snap (i : Info) (t : ℕ) : ℕ × ℕ :=
  ((if t=0 then (src i).1 else i.rs[t-1]?.getD (dst i).1),
    ((src i).2 + bitsParity 3 (i.mask%(1 <<< t)))%2)

private def Leaf (i : Info) (t : ℕ) : Prop :=
  let w := off i (t+1) - off i t
  smallRun i.d i.s.1 w (level w) (snap i t) = snap i (t+1)

private instance (i : Info) (t : ℕ) : Decidable (Leaf i t) := by
  unfold Leaf
  infer_instance

private inductive Leafs (i : Info) : ℕ → Prop
  | zero : Leafs i 0
  | next {t} (hs : Leafs i t) (h : Leaf i t) : Leafs i (t+1)

private theorem Leafs.sound {i : Info} {n : ℕ} (hs : Leafs i n) (hd : 0<i.d)
    (hv : (src i).1<i.d) (hp : (src i).2<2) (h0 : snap i 0=src i) :
    run i.d i.s.1 (off i n) (src i) = snap i n := by
  induction hs with
  | zero =>
    rw [h0, show off i 0 = 0 by simp [off]]
    exact run_zero _ _ _ _ hv hp
  | @next t hs hc ih =>
    have ht : off i t ≤ off i (t+1) := by
      unfold off
      exact min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    apply joinRun i.d i.s.1 (off i (t+1)) (off i t) (off i (t+1)-off i t)
      (src i) (snap i t) (snap i (t+1)) hd (by omega) ih
    simpa only [Leaf,smallRun_eq] using hc

private def basicGate (i : Info) (n : ℕ) : Bool :=
  decide (i.st.1<i.d ∧ i.st.2<2 ∧ (hi i).1<i.d ∧ (hi i).2<2 ∧
    (src i).1<i.d ∧ (src i).2<2) &&
    (snap i 0 == src i) && (snap i n == dst i) && (off i n == gap i) &&
    (suffix i.d i.s (hi i) == i.out) &&
    (if forward i then runMod i.d i.s.1 i.ell i.st.1 == i.st.1
     else (runMod i.d i.s.1 i.ell (hi i).1 == (hi i).1) &&
       ((gap i + i.e) % (i.ell+i.ell) == 0))

private def Correct (i : Info) := fullWord i.d i.e i.st i.s = i.out

private theorem valid_of_gate (i : Info) (n : ℕ) (hd : 0<i.d)
    (hg : basicGate i n=true) (hs : Leafs i n) : Correct i := by
  simp only [basicGate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨h1,h2,h3,h4,h5,h6⟩,h0⟩,hend⟩,hlen⟩,hsuf⟩,hret⟩ := hg
  have hr := hs.sound hd h5 h6 h0
  rw [hlen,hend] at hr
  rw [suffix_eq] at hsuf
  unfold Correct fullWord
  suffices ht : run i.d i.s.1 i.e i.st = hi i by rw [ht,hsuf]
  by_cases hf : reduced i ≤ i.ell
  · have hfb : forward i = true := by simp [forward,hf]
    simp [hfb] at hret
    apply run_forward i.d hd i.s.1 i.e i.ell (reduced i) 0 i.st.1 i.st.2 (hi i)
      h2 (runMod_ret _ _ _ _ hd hret) rfl
    rw [smallRun_eq]
    simpa [gap,src,dst,hfb] using hr
  · have hfb : forward i = false := by simp [forward,hf]
    simp [hfb] at hret
    apply run_backward i.d hd i.s.1 i.e i.ell (gap i) 0 (hi i).1 (hi i).2 i.st
      h3 h4 (runMod_ret _ _ _ _ hd hret.1) hret.2
    rw [smallRun_eq]
    simpa [src,dst,hfb] using hr

private structure Cell where
  ell : ℕ
  z : ℕ
  mask : ℕ
  hiR : ℕ
  rs : List ℕ
  deriving Inhabited

private structure RowInfo where
  d : ℕ
  a : ℕ
  words : List (Bool × ℕ)
  data : List Cell

private def atWord (r : RowInfo) (j : ℕ) : Info :=
  let c := r.data[j]?.getD default
  let prev := if j=0 then (0,0) else unpack (r.data[j-1]?.getD default).z
  ⟨r.d,r.a-192,r.words[j]?.getD (false,0),prev,c.ell,unpack c.z,c.mask,c.hiR,c.rs⟩

private inductive FastChain (d e : ℕ) : List (Bool × ℕ) → List (ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ → Prop
  | nil (st : ℕ × ℕ) : FastChain d e [] [] st st
  | step {s ss l z zs st fin}
      (h : fullWord d e st s = unpack z)
      (rest : FastChain d e ss zs (unpack z) fin) :
      FastChain d e (s::ss) ((l,z)::zs) st fin

private theorem FastChain.sound {d e : ℕ} {ss cs st fin} (hc : FastChain d e ss cs st fin) :
    ss.foldl (fullWord d e) st = fin := by
  induction hc with
  | nil => rfl
  | step h rest ih => simp only [List.foldl_cons,h,ih]

private lemma extend_pow_mod {n r d m s : ℕ} (b : ℕ) (h : 2^n ≡ r [MOD d])
    (hm : n+n+b = m) (hs : (r*r*2^b)%d = s) : 2^m ≡ s [MOD d] := by
  subst m s
  rw [pow_add, pow_add]
  exact ((h.mul h).mul (Nat.ModEq.refl _)).trans (Nat.mod_modEq _ _).symm



private def word26 : List (Bool × ℕ) := ([(false, 0), (true, 6277101735386680763835789423207650904892312113478050512896), (false, 59190128811701203599359999), (true, 6277101735386680763835789423207565935930807093302485712896), (false, 102339530601744675672575999), (true, 6277101735386680763835789423207595541957035606791357316096), (false, 35770355645907606826362623), (true, 6277101735386680763835789423207652669634137476537055832896), (false, 4144457803247115877036799), (true, 6277101735386680763835789423207665414733050931622660402896), (false, 196928100451110820242879), (true, 6277101735386680763835789423207666384220341069165521730396), (false, 4284218746244111474799), (true, 6277101735386680763835789423207666415621810885721300967771), (false, 45145946926994481864), (true, 6277101735386680763835789423207666416098798071610559959146), (false, 234961569422786049), (true, 6277101735386680763835789423207666416102342471710715970021), (false, 595667304367134), (true, 6277101735386680763835789423207666416102355421900096687896), (false, 696829576299), (true, 6277101735386680763835789423207666416102355444446787408021), (false, 333685494), (true, 6277101735386680763835789423207666416102355444464029654146), (false, 50049), (true, 6277101735386680763835789423207666416102355444464034512571), (false, 0)] : List (Bool × ℕ))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma falling26 (x B : ℕ) (hx : 0 < x) (hB : B = 6277101735386680763835789423207666416102355444464034512896) :
    word26.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 26 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 6277101735386680763835789423207666416102355444464034512571) 50049) 6277101735386680763835789423207666416102355444464029654146) 333685494) 6277101735386680763835789423207666416102355444446787408021) 696829576299) 6277101735386680763835789423207666416102355421900096687896) 595667304367134) 6277101735386680763835789423207666416102342471710715970021) 234961569422786049) 6277101735386680763835789423207666416098798071610559959146) 45145946926994481864) 6277101735386680763835789423207666415621810885721300967771) 4284218746244111474799) 6277101735386680763835789423207666384220341069165521730396) 196928100451110820242879) 6277101735386680763835789423207665414733050931622660402896) 4144457803247115877036799) 6277101735386680763835789423207652669634137476537055832896) 35770355645907606826362623) 6277101735386680763835789423207595541957035606791357316096) 102339530601744675672575999) 6277101735386680763835789423207565935930807093302485712896) 59190128811701203599359999) 6277101735386680763835789423207650904892312113478050512896) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 6277101735386680763835789423207666416102355444464034512896) :
            y.succ * 6277101735386680763835789423207666416102355444464034512896 - j = y * 6277101735386680763835789423207666416102355444464034512896 + (6277101735386680763835789423207666416102355444464034512896 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 6277101735386680763835789423207666416102355444464034512896).descFactorial j = r)
            (hj : j ≤ 6277101735386680763835789423207666416102355444464034512896) :
            (y.succ * 6277101735386680763835789423207666416102355444464034512896).descFactorial (j+1) = (y * 6277101735386680763835789423207666416102355444464034512896 + (6277101735386680763835789423207666416102355444464034512896 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 6277101735386680763835789423207666416102355444464034512896).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        have f24 := lift 23 _ f23 (by decide)
        have f25 := lift 24 _ f24 (by decide)
        have f26 := lift 25 _ f25 (by decide)
        rw [f26]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring


private theorem cert26 (a : ℕ) (cs : List (ℕ × ℕ)) (ha : 192 ≤ a)
    (h : FastChain 48076088562799171875 (a-192) word26.reverse cs (0,0) (0,0)) :
    wt ((2^a).descFactorial 26 / 48076088562799171875) % 2 = 0 := by
  have hf := falling26 (2^(a-192)) (2^192) (by positivity) (by decide)
  rw [← pow_add, Nat.sub_add_cancel ha] at hf
  rw [← fullEval 48076088562799171875 26 a word26 ha (by decide) (by dsimp only [word26]; decide) hf]
  exact congrArg Prod.snd (h.sound)
private lemma period26 : 2^3447969525000 ≡ 1 [MOD 48076088562799171875] := by
  have h1 : 2^1 ≡ 2 [MOD 48076088562799171875] := by decide
  have h3 : 2^3 ≡ 8 [MOD 48076088562799171875] := extend_pow_mod 1 h1 (by decide) (by decide)
  have h6 : 2^6 ≡ 64 [MOD 48076088562799171875] := extend_pow_mod 0 h3 (by decide) (by decide)
  have h12 : 2^12 ≡ 4096 [MOD 48076088562799171875] := extend_pow_mod 0 h6 (by decide) (by decide)
  have h25 : 2^25 ≡ 33554432 [MOD 48076088562799171875] := extend_pow_mod 1 h12 (by decide) (by decide)
  have h50 : 2^50 ≡ 1125899906842624 [MOD 48076088562799171875] := extend_pow_mod 0 h25 (by decide) (by decide)
  have h100 : 2^100 ≡ 27716529481312736626 [MOD 48076088562799171875] := extend_pow_mod 0 h50 (by decide) (by decide)
  have h200 : 2^200 ≡ 28809889197418176376 [MOD 48076088562799171875] := extend_pow_mod 0 h100 (by decide) (by decide)
  have h401 : 2^401 ≡ 28635760574012596127 [MOD 48076088562799171875] := extend_pow_mod 1 h200 (by decide) (by decide)
  have h802 : 2^802 ≡ 31375896298600618879 [MOD 48076088562799171875] := extend_pow_mod 0 h401 (by decide) (by decide)
  have h1605 : 2^1605 ≡ 26112754070786323907 [MOD 48076088562799171875] := extend_pow_mod 1 h802 (by decide) (by decide)
  have h3211 : 2^3211 ≡ 125615168461020548 [MOD 48076088562799171875] := extend_pow_mod 1 h1605 (by decide) (by decide)
  have h6422 : 2^6422 ≡ 12689277343084517179 [MOD 48076088562799171875] := extend_pow_mod 0 h3211 (by decide) (by decide)
  have h12844 : 2^12844 ≡ 11502896505193118041 [MOD 48076088562799171875] := extend_pow_mod 0 h6422 (by decide) (by decide)
  have h25689 : 2^25689 ≡ 2026781142297011612 [MOD 48076088562799171875] := extend_pow_mod 1 h12844 (by decide) (by decide)
  have h51378 : 2^51378 ≡ 10746489875016307294 [MOD 48076088562799171875] := extend_pow_mod 0 h25689 (by decide) (by decide)
  have h102757 : 2^102757 ≡ 1307075609649111122 [MOD 48076088562799171875] := extend_pow_mod 1 h51378 (by decide) (by decide)
  have h205514 : 2^205514 ≡ 12233519928196458259 [MOD 48076088562799171875] := extend_pow_mod 0 h102757 (by decide) (by decide)
  have h411029 : 2^411029 ≡ 47654097294607012787 [MOD 48076088562799171875] := extend_pow_mod 1 h205514 (by decide) (by decide)
  have h822059 : 2^822059 ≡ 35564370333863358488 [MOD 48076088562799171875] := extend_pow_mod 1 h411029 (by decide) (by decide)
  have h1644119 : 2^1644119 ≡ 40244872331465464163 [MOD 48076088562799171875] := extend_pow_mod 1 h822059 (by decide) (by decide)
  have h3288239 : 2^3288239 ≡ 38741001690490987388 [MOD 48076088562799171875] := extend_pow_mod 1 h1644119 (by decide) (by decide)
  have h6576479 : 2^6576479 ≡ 21619439111026093838 [MOD 48076088562799171875] := extend_pow_mod 1 h3288239 (by decide) (by decide)
  have h13152959 : 2^13152959 ≡ 11744597940071734238 [MOD 48076088562799171875] := extend_pow_mod 1 h6576479 (by decide) (by decide)
  have h26305919 : 2^26305919 ≡ 2373688211660428163 [MOD 48076088562799171875] := extend_pow_mod 1 h13152959 (by decide) (by decide)
  have h52611839 : 2^52611839 ≡ 7728086541146609138 [MOD 48076088562799171875] := extend_pow_mod 1 h26305919 (by decide) (by decide)
  have h105223679 : 2^105223679 ≡ 11005273245976221713 [MOD 48076088562799171875] := extend_pow_mod 1 h52611839 (by decide) (by decide)
  have h210447358 : 2^210447358 ≡ 27012461488125857494 [MOD 48076088562799171875] := extend_pow_mod 0 h105223679 (by decide) (by decide)
  have h420894717 : 2^420894717 ≡ 10515277592933935697 [MOD 48076088562799171875] := extend_pow_mod 1 h210447358 (by decide) (by decide)
  have h841789434 : 2^841789434 ≡ 38395541322783594559 [MOD 48076088562799171875] := extend_pow_mod 0 h420894717 (by decide) (by decide)
  have h1683578869 : 2^1683578869 ≡ 27934809643935324587 [MOD 48076088562799171875] := extend_pow_mod 1 h841789434 (by decide) (by decide)
  have h3367157739 : 2^3367157739 ≡ 38735715167186019263 [MOD 48076088562799171875] := extend_pow_mod 1 h1683578869 (by decide) (by decide)
  have h6734315478 : 2^6734315478 ≡ 36565950747148985044 [MOD 48076088562799171875] := extend_pow_mod 0 h3367157739 (by decide) (by decide)
  have h13468630957 : 2^13468630957 ≡ 3394493698392223247 [MOD 48076088562799171875] := extend_pow_mod 1 h6734315478 (by decide) (by decide)
  have h26937261914 : 2^26937261914 ≡ 39137143681530035509 [MOD 48076088562799171875] := extend_pow_mod 0 h13468630957 (by decide) (by decide)
  have h53874523828 : 2^53874523828 ≡ 22211375709400920331 [MOD 48076088562799171875] := extend_pow_mod 0 h26937261914 (by decide) (by decide)
  have h107749047656 : 2^107749047656 ≡ 26243924739370962061 [MOD 48076088562799171875] := extend_pow_mod 0 h53874523828 (by decide) (by decide)
  have h215498095312 : 2^215498095312 ≡ 10906978442174508346 [MOD 48076088562799171875] := extend_pow_mod 0 h107749047656 (by decide) (by decide)
  have h430996190625 : 2^430996190625 ≡ 5320841660808264557 [MOD 48076088562799171875] := extend_pow_mod 1 h215498095312 (by decide) (by decide)
  have h861992381250 : 2^861992381250 ≡ 40891878479639281249 [MOD 48076088562799171875] := extend_pow_mod 0 h430996190625 (by decide) (by decide)
  have h1723984762500 : 2^1723984762500 ≡ 22624041676611375001 [MOD 48076088562799171875] := extend_pow_mod 0 h861992381250 (by decide) (by decide)
  have h3447969525000 : 2^3447969525000 ≡ 1 [MOD 48076088562799171875] := extend_pow_mod 0 h1723984762500 (by decide) (by decide)
  exact h3447969525000

private lemma lift26 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (1496345 + 30618000*(i%225225))).descFactorial 26 / 48076088562799171875)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (1496345 + 30618000*i)).choose 26) = true := by
  apply (periodic_column (t := 192) (l := 3447969525000) (d := 48076088562799171875) (z := 23)
    (ds := ([(false, 0), (true, 6277101735386680763835789423207650904892312113478050512896), (false, 59190128811701203599359999), (true, 6277101735386680763835789423207565935930807093302485712896), (false, 102339530601744675672575999), (true, 6277101735386680763835789423207595541957035606791357316096), (false, 35770355645907606826362623), (true, 6277101735386680763835789423207652669634137476537055832896), (false, 4144457803247115877036799), (true, 6277101735386680763835789423207665414733050931622660402896), (false, 196928100451110820242879), (true, 6277101735386680763835789423207666384220341069165521730396), (false, 4284218746244111474799), (true, 6277101735386680763835789423207666415621810885721300967771), (false, 45145946926994481864), (true, 6277101735386680763835789423207666416098798071610559959146), (false, 234961569422786049), (true, 6277101735386680763835789423207666416102342471710715970021), (false, 595667304367134), (true, 6277101735386680763835789423207666416102355421900096687896), (false, 696829576299), (true, 6277101735386680763835789423207666416102355444446787408021), (false, 333685494), (true, 6277101735386680763835789423207666416102355444464029654146), (false, 50049), (true, 6277101735386680763835789423207666416102355444464034512571), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period26 (by decide)
    (fun e => by rw [pow_add]; exact falling26 (2 ^ e) (2 ^ 192) (by positivity) (by decide))
    (by decide)).2
  rw [show (1496345+30618000*i-192) % (3447969525000+3447969525000) + 192 = (1496345 + 30618000*(i%225225)) by omega]
  exact hc


private def R26_25 : RowInfo := ⟨48076088562799171875,766946345,word26.reverse,[⟨1,0,0,0,[]⟩,⟨3447969525000,86189621118462961514,1,18227272128070692991,[43004773128440062500,31319975161565062500,8293030136578687500]⟩,⟨1723984762500,81389196268889990747,10,187740578216661194,[10589374396901683882,24242421444200683882,29863173578606918257]⟩,⟨1149323175000,3584447894746811836,13,22977165728952140882,[14220093490739057873,14186496034148385998,30785813060976464123]⟩,⟨3447969525000,84044574650966151290,9,7882185105505770406,[10553332179530077793,4022062878944687168,40934182740623218418]⟩,⟨492567075000,84974012321796804445,1,27140462280696307206,[36365305908261325645,3304253013425013145,8993464977086200645]⟩,⟨23455575000,9788027427392649757,12,16969155196281253224,[24977644024856183472,14596073758741058472,45866697307808605347]⟩,⟨3447969525000,13546750364589915657,2,37683270711186860467,[48041229533681215503,24273423861027246753,46415514669068262378]⟩,⟨3447969525000,14669021719056416560,4,47726542174221532001,[26936291283152707828,3898023131675145328,42141063734897614078]⟩,⟨63851287500,38537970151825738085,14,16664469227775223001,[12538862592262895780,34545928381428255155,32429329251593505155]⟩,⟨1723984762500,13674769713156405237,1,41522344986727466164,[13474175896122400292,37724725230493478417,44167224892034415917]⟩,⟨22389412500,91481711282830850016,7,16099402172602517922,[14790439559556202618,33655926880734296368,13080071844740827618]⟩,⟨11727787500,49331472079170611040,12,2490984557617284561,[14094231225300784383,43593154083503659383,47583677747915800008]⟩,⟨1723984762500,91639817619380310944,4,2239587329239343206,[32389344025491446145,23646255366293180520,37191975089065711770]⟩,⟨1723984762500,45405726254274417256,4,7217747797641195974,[5600987275714905472,32037330603586202347,18235143208390999222]⟩,⟨574661587500,39508121614055529406,7,12067592303969462342,[47808278087388349253,36349533114095974253,15119214524560286753]⟩,⟨1723984762500,38862850389392901801,14,41592182822973702001,[38883830686043061578,47717469452723811578,46903902088184108453]⟩,⟨492567075000,15306539821717396014,3,6557099368430317041,[37614916528432544650,10281922213397482150,44408586828855560275]⟩,⟨1303087500,1018133939193155746,7,12667086337641813819,[24168741807824807382,43048826504189526132,10516655650932932382]⟩,⟨127702575000,54151897908918793087,15,17673665896128512132,[33777675955121609123,18609585528163905998,16798378336941218498]⟩,⟨14189175000,44794464033194405549,5,13048856735326876656,[30001749197422005918,39123639853477380918,36129646283354365293]⟩,⟨567567000,32388136308487505250,2,9278978598198437174,[30980259834251640299]⟩,⟨37837800,73800637609157707499,0,5699332802391072750,[]⟩,⟨1081080,5208119986802040001,0,2221358796280732499,[]⟩,⟨51480,44377927904122312499,0,9868706842348777500,[]⟩,⟨12,0,1,36981606586768593749,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W26_25_0 : Correct (atWord R26_25 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W26_25_1 : Correct (atWord R26_25 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_2 : Correct (atWord R26_25 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_3 : Correct (atWord R26_25 3) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_4 : Correct (atWord R26_25 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_5 : Correct (atWord R26_25 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_6 : Correct (atWord R26_25 6) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_7 : Correct (atWord R26_25 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_8 : Correct (atWord R26_25 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_9 : Correct (atWord R26_25 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_10 : Correct (atWord R26_25 10) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_11 : Correct (atWord R26_25 11) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_12 : Correct (atWord R26_25 12) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_13 : Correct (atWord R26_25 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_14 : Correct (atWord R26_25 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_15 : Correct (atWord R26_25 15) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_16 : Correct (atWord R26_25 16) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_17 : Correct (atWord R26_25 17) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_18 : Correct (atWord R26_25 18) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_19 : Correct (atWord R26_25 19) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W26_25_20 : Correct (atWord R26_25 20) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W26_25_21 : Correct (atWord R26_25 21) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W26_25_22 : Correct (atWord R26_25 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W26_25_23 : Correct (atWord R26_25 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W26_25_24 : Correct (atWord R26_25 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W26_25_25 : Correct (atWord R26_25 25) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W26_25_26 : Correct (atWord R26_25 26) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c26_25 : wt ((2^766946345).descFactorial 26/48076088562799171875)%2=0 := by
  apply cert26 766946345 (R26_25.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W26_25_0 (.step W26_25_1 (.step W26_25_2 (.step W26_25_3 (.step W26_25_4 (.step W26_25_5 (.step W26_25_6 (.step W26_25_7 (.step W26_25_8 (.step W26_25_9 (.step W26_25_10 (.step W26_25_11 (.step W26_25_12 (.step W26_25_13 (.step W26_25_14 (.step W26_25_15 (.step W26_25_16 (.step W26_25_17 (.step W26_25_18 (.step W26_25_19 (.step W26_25_20 (.step W26_25_21 (.step W26_25_22 (.step W26_25_23 (.step W26_25_24 (.step W26_25_25 (.step W26_25_26 (.nil _))))))))))))))))))))))))))))


private theorem family_of_certificate26 (r a i : ℕ)
    (h : i % 225225 = r) (ha : 1496345+30618000*r=a)
    (cert : wt ((2^a).descFactorial 26 / 48076088562799171875) % 2 = 0) :
    ∃ j ∈ List.range' 1 (2^(1496345+30618000*i)), OeisA249609.isEvil ((2^(1496345+30618000*i)).choose j) = true := by
  subst r
  subst a
  apply witness _ 26 (by decide) (le_trans (by decide : 26 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega)))
  apply lift26 i
  exact cert

/-- A witness on the full arithmetic progression i ≡ 25 (mod 225225). -/
theorem family_25 (i : ℕ) (h : i % 225225 = 25) : ∃ j ∈ List.range' 1 (2^(1496345+30618000*i)), OeisA249609.isEvil ((2^(1496345+30618000*i)).choose j) = true :=
  family_of_certificate26 25 766946345 i h (by decide) c26_25

end PascalLateDigit

#print axioms PascalLateDigit.family_25
