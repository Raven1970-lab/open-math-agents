import PascalCertCommon

namespace PascalCertified17
open PascalCertCommon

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
  stepPlain d (2^90) s.2 (run d s.1 e st)

private theorem fullFold_spec (d e : ℕ) (hd : 0 < d) :
    ∀ (ls : List (Bool × ℕ)) (n : ℕ), (∀ s ∈ ls, s.2 < 2^90) →
    ls.foldl (fullWord d e) (n%d, wt (n/d)%2) =
      let m := ls.foldl (fun acc s => (acc * 2^e + fillBit s.1 e) * 2^90 + s.2) n
      (m%d, wt (m/d)%2)
  | [], _, _ => rfl
  | s :: ss, n, hh => by
    simp only [List.foldl_cons, fullWord, run]
    rw [stepPlain_spec d e _ n hd (fill_lt _ _),
      stepPlain_spec d 90 _ _ hd (hh _ (by simp))]
    exact fullFold_spec d e hd ss _ (fun t ht => hh t (by simp [ht]))

private theorem fullEval (d k r : ℕ) (ds : List (Bool × ℕ)) (hr : 90 ≤ r) (hd : 0 < d)
    (hs : ∀ s ∈ ds, s.2 < 2^90)
    (hf : ds.foldr (fun s n => (n * 2^(r-90) + fillBit s.1 (r-90)) * 2^90 + s.2) 0 =
      (2^r).descFactorial k) :
    (ds.reverse.foldl (fullWord d (r-90)) (0,0)).2 = wt ((2^r).descFactorial k / d)%2 := by
  have hh := fullFold_spec d (r-90) hd ds.reverse 0 (by simpa using hs)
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
  let q := (r*2^90 + s.2)/d
  (r, (out.2 + bitsParity 4 q)%2)

private def suffix (d : ℕ) (s : Bool × ℕ) (hi : ℕ × ℕ) : ℕ × ℕ :=
  let n := hi.1*2^90+s.2
  (n%d, (hi.2+bitsParity 4 (n/d))%2)

private theorem suffix_eq (d : ℕ) (s : Bool × ℕ) (hi : ℕ × ℕ) :
    suffix d s hi = stepPlain d (2^90) s.2 hi := by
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
  let q := (i.hiR * 2^90 + i.s.2)/i.d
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
  ⟨r.d,r.a-90,r.words[j]?.getD (false,0),prev,c.ell,unpack c.z,c.mask,c.hiR,c.rs⟩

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
private def word22 : List (Bool × ℕ) :=
  [(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem falling22 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    word22.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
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
        rw [f22]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring



private theorem cert22 (a : ℕ) (cs : List (ℕ × ℕ)) (ha : 90 ≤ a)
    (h : FastChain 2143861251406875 (a-90) word22.reverse cs (0,0) (0,0)) :
    wt ((2^a).descFactorial 22 / 2143861251406875) % 2 = 0 := by
  have hf := falling22 (2^(a-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, Nat.sub_add_cancel ha] at hf
  rw [← fullEval 2143861251406875 22 a word22 ha (by decide) (by dsimp only [word22]; decide) hf]
  exact congrArg Prod.snd (h.sound)
private def word23 : List (Bool × ℕ) :=
  [(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem falling23 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    word23.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 23 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123971) 30106) 1237940039285380274896883909) 116896625) 1237940039285380270353077026) 136717357941) 1237940039285377018808020794) 62382416421940) 1237940039284409024438184311) 12363045847086206) 1237940039156373615080792929) 1103230881185949735) 1237940031577979173601763156) 43714229649594412831) 1237939839963402053832986864) 720308216440924653695) 1237938017598003364216382656) 4280722865357147142911) 1237933490600527571830426624) 6756146673770930687999) 1237935890808600939444404224) 1124000727777607680000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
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
        rw [f23]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring



private theorem cert23 (a : ℕ) (cs : List (ℕ × ℕ)) (ha : 90 ≤ a)
    (h : FastChain 49308808782358125 (a-90) word23.reverse cs (0,0) (0,0)) :
    wt ((2^a).descFactorial 23 / 49308808782358125) % 2 = 0 := by
  have hf := falling23 (2^(a-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, Nat.sub_add_cancel ha] at hf
  rw [← fullEval 49308808782358125 23 a word23 ha (by decide) (by dsimp only [word23]; decide) hf]
  exact congrArg Prod.snd (h.sound)
private def R22_52 : RowInfo := ⟨2143861251406875,1593632345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2946360021204202,28,26560390869967,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625]⟩,⟨3536379000,2859538786441612,39,876825161284018,[779292620183351,656724069518351,40167400823351,783161935007726,1714583715486476,1401225763862726]⟩,⟨130977000,4156415737340568,0,1772716596928550,[]⟩,⟨1178793000,1357603934605667,10,2008311140151537,[963039959715912,1345103966325912,192526300532787]⟩,⟨196465500,4234910259873655,0,881612672360561,[]⟩,⟨196465500,2785877595747576,0,426422195474661,[]⟩,⟨1768189500,3373542870193186,29,364501450903126,[1678166755105038,1871335823044413,446100814532538,1079334792000663,664735515006288,1191718537382538]⟩,⟨1768189500,570619213915762,25,739244286962149,[1540331377575968,1622029333180343,1599048746918468,987247651380968,1647375197474093,1808703143119718]⟩,⟨589396500,2570060724401587,0,1799274032374025,[723492058897256]⟩,⟨589396500,579359103330851,0,1373218526028999,[2139616034319543]⟩,⟨196465500,2064881083376125,0,1373822924710742,[]⟩,⟨196465500,1920246814240608,1,625381289090766,[]⟩,⟨353637900,3301189623013108,0,408669590810239,[]⟩,⟨1768189500,2032713447032704,6,76994488807147,[137273309822804,1117114816223429,573259177131554,1980520971077804,514417558560929,708914255440304]⟩,⟨589396500,1699808287643622,2,390148458123578,[1506260674941977]⟩,⟨196465500,2002946353684955,1,1670513661120798,[]⟩,⟨130977000,3983166628787700,0,1569465016608203,[]⟩,⟨1746360,443365063580248,0,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_52_0 : Correct (atWord R22_52 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_52_1 : Correct (atWord R22_52 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_52_2 : Correct (atWord R22_52 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_52_3 : Correct (atWord R22_52 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_52_4 : Correct (atWord R22_52 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_52_5 : Correct (atWord R22_52 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_6 : Correct (atWord R22_52 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_52_7 : Correct (atWord R22_52 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_52_8 : Correct (atWord R22_52 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_52_9 : Correct (atWord R22_52 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_52_10 : Correct (atWord R22_52 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_52_11 : Correct (atWord R22_52 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_12 : Correct (atWord R22_52 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_13 : Correct (atWord R22_52 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_52_14 : Correct (atWord R22_52 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_52_15 : Correct (atWord R22_52 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_52_16 : Correct (atWord R22_52 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_17 : Correct (atWord R22_52 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_18 : Correct (atWord R22_52 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_19 : Correct (atWord R22_52 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_20 : Correct (atWord R22_52 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_21 : Correct (atWord R22_52 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_52_22 : Correct (atWord R22_52 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_52 : wt ((2^1593632345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1593632345 (R22_52.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_52_0 (.step W22_52_1 (.step W22_52_2 (.step W22_52_3 (.step W22_52_4 (.step W22_52_5 (.step W22_52_6 (.step W22_52_7 (.step W22_52_8 (.step W22_52_9 (.step W22_52_10 (.step W22_52_11 (.step W22_52_12 (.step W22_52_13 (.step W22_52_14 (.step W22_52_15 (.step W22_52_16 (.step W22_52_17 (.step W22_52_18 (.step W22_52_19 (.step W22_52_20 (.step W22_52_21 (.step W22_52_22 (.nil _))))))))))))))))))))))))
private def R22_66 : RowInfo := ⟨2143861251406875,2022284345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3855876915740453,220,481318838138092,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250]⟩,⟨3536379000,1040504997369112,479,2111169518154643,[1234051067451476,1111482516786476,494925848091476,1237920382275851,25480911347726,1855984211130851,808825113173351,558237501338351]⟩,⟨130977000,4026484752406818,1,1707751104461675,[]⟩,⟨1178793000,3436499693545666,2,903897768214662,[2002487839185912]⟩,⟨196465500,207049726927404,0,1011543657294311,[]⟩,⟨196465500,187257897072576,1,1270973597544036,[]⟩,⟨1768189500,2593956960590686,91,2118569747508751,[376673009285626,904428370530001,695712617439376,402931761180001,1570874032912501,787734023165626]⟩,⟨1768189500,440688228982012,3,674278794495274,[1017395097709024,1599942934149649,1863733624183399,1290095979287149,293616762999649,897121674129649]⟩,⟨589396500,751026935329087,3,889757137837775,[713713767388400]⟩,⟨589396500,59635163595850,0,1113356556161499,[1285616910767124]⟩,⟨196465500,245847294303625,1,464306030174492,[]⟩,⟨196465500,1790315829306859,0,560415796623891,[]⟩,⟨353637900,3950844547681859,0,733497053144614,[]⟩,⟨1768189500,863334582628955,31,1636166308012147,[1484227688934022,486754887299647,139834887678397,466505232558397,1395086281895272,775358193595897]⟩,⟨589396500,530429423239872,3,1949320277328578,[518693480986703]⟩,⟨196465500,1223360444082455,1,1280720706319548,[]⟩,⟨130977000,2423994809582700,1,789879107005703,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_66_0 : Correct (atWord R22_66 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_66_1 : Correct (atWord R22_66 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_66_2 : Correct (atWord R22_66 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_66_3 : Correct (atWord R22_66 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_66_4 : Correct (atWord R22_66 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_66_5 : Correct (atWord R22_66 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_6 : Correct (atWord R22_66 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_66_7 : Correct (atWord R22_66 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_66_8 : Correct (atWord R22_66 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_66_9 : Correct (atWord R22_66 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_66_10 : Correct (atWord R22_66 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_66_11 : Correct (atWord R22_66 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_12 : Correct (atWord R22_66 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_13 : Correct (atWord R22_66 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_66_14 : Correct (atWord R22_66 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_66_15 : Correct (atWord R22_66 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_66_16 : Correct (atWord R22_66 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_17 : Correct (atWord R22_66 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_18 : Correct (atWord R22_66 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_19 : Correct (atWord R22_66 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_20 : Correct (atWord R22_66 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_21 : Correct (atWord R22_66 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_66_22 : Correct (atWord R22_66 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_66 : wt ((2^2022284345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2022284345 (R22_66.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_66_0 (.step W22_66_1 (.step W22_66_2 (.step W22_66_3 (.step W22_66_4 (.step W22_66_5 (.step W22_66_6 (.step W22_66_7 (.step W22_66_8 (.step W22_66_9 (.step W22_66_10 (.step W22_66_11 (.step W22_66_12 (.step W22_66_13 (.step W22_66_14 (.step W22_66_15 (.step W22_66_16 (.step W22_66_17 (.step W22_66_18 (.step W22_66_19 (.step W22_66_20 (.step W22_66_21 (.step W22_66_22 (.nil _))))))))))))))))))))))))
private def R22_67 : RowInfo := ⟨2143861251406875,2052902345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,551917584567953,220,973200423958717,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250]⟩,⟨3536379000,3973232943016612,491,1433672239571518,[1113400867155851,1909629995665226,986807433912101,1117270181980226,823628390226476,204004545544601,688174912877726,1356384980217101]⟩,⟨130977000,1873342716361818,1,631180086439175,[]⟩,⟨1178793000,1134865103290666,0,1896941724494037,[545404651000287]⟩,⟨196465500,3900802012901154,1,714558548874311,[]⟩,⟨196465500,3676832921007576,1,871899858104661,[]⟩,⟨1768189500,3150804038878186,52,253132035245626,[348830655371251,264054230499376,974136156583126,375089407265626,930499892881876]⟩,⟨1768189500,125141551285762,28,516505455647149,[247089972744649,1748435488359649,1705960285335274,519790854322774,442109317209649]⟩,⟨589396500,621095950395336,3,824791645370900,[648748274921525]⟩,⟨589396500,1860107383392100,0,2013592666059624,[1267055341490874]⟩,⟨196465500,2566043453834875,0,1624404109940117,[]⟩,⟨196465500,249705579378109,1,1933971923066391,[]⟩,⟨353637900,1240855433349358,1,1522363747385239,[]⟩,⟨1768189500,2923668772292705,21,522472151437147,[1595597104591522,904390196015272,1170001982510272,577874648215897,1812721590610897]⟩,⟨589396500,3203295399019873,2,1141892013811703,[1242594682760453]⟩,⟨196465500,555143950137455,0,946612459347048,[]⟩,⟨130977000,1087561821692700,0,121662613060703,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_67_0 : Correct (atWord R22_67 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_67_1 : Correct (atWord R22_67 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_67_2 : Correct (atWord R22_67 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_67_3 : Correct (atWord R22_67 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_67_4 : Correct (atWord R22_67 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_67_5 : Correct (atWord R22_67 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_6 : Correct (atWord R22_67 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_67_7 : Correct (atWord R22_67 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_67_8 : Correct (atWord R22_67 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_67_9 : Correct (atWord R22_67 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_67_10 : Correct (atWord R22_67 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_67_11 : Correct (atWord R22_67 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_12 : Correct (atWord R22_67 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_13 : Correct (atWord R22_67 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_67_14 : Correct (atWord R22_67 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_67_15 : Correct (atWord R22_67 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_67_16 : Correct (atWord R22_67 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_17 : Correct (atWord R22_67 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_18 : Correct (atWord R22_67 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_19 : Correct (atWord R22_67 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_20 : Correct (atWord R22_67 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_21 : Correct (atWord R22_67 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_67_22 : Correct (atWord R22_67 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_67 : wt ((2^2052902345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2052902345 (R22_67.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_67_0 (.step W22_67_1 (.step W22_67_2 (.step W22_67_3 (.step W22_67_4 (.step W22_67_5 (.step W22_67_6 (.step W22_67_7 (.step W22_67_8 (.step W22_67_9 (.step W22_67_10 (.step W22_67_11 (.step W22_67_12 (.step W22_67_13 (.step W22_67_14 (.step W22_67_15 (.step W22_67_16 (.step W22_67_17 (.step W22_67_18 (.step W22_67_19 (.step W22_67_20 (.step W22_67_21 (.step W22_67_22 (.nil _))))))))))))))))))))))))
private def R22_137 : RowInfo := ⟨2143861251406875,4196162345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,811779554435453,3278,1103131408892467,[1892952112033717,964528245429967,1446465401143717,1229276317376842,1577593674030592,1822900255564342,1943564871105592,1403667862596217,1049760077128717,1060322235204967,1842738178029967]⟩,⟨3536379000,3453509003281613,839,1173810269704018,[1743710117109643,1009338220946518,1476592219174018,1973397882917143,2014775126544643,194645516887768,973179665794018,1700356612134643,1143458121002143,1304823393834643,170559346888393]⟩,⟨130977000,1223687791693069,1,306352624104800,[]⟩,⟨1178793000,2953898892363166,1,662597367623412,[1454921545536537,1224453766030287]⟩,⟨196465500,912389359424905,1,1364213473543061,[]⟩,⟨196465500,3546901936073826,0,806934365637786,[]⟩,⟨1768189500,3540596993679436,1,448028512646251,[1139881246093788,1639316207091288]⟩,⟨1768189500,3763209129430762,5,191677993312774,[1317592546260968,786758715749093]⟩,⟨589396500,101372010660337,3,564929675503400,[388886305054025,2140277623963400]⟩,⟨589396500,3549210187530851,2,714282816722124,[2111606743560249,289320053139624]⟩,⟨196465500,2046319514099874,0,1364542140072617,[]⟩,⟨196465500,3887773157523108,1,1609144460732016,[]⟩,⟨353637900,201407553879358,0,1002639807650239,[]⟩,⟨1768189500,1364496953087705,2,1886747493241522,[1650041205837179,179755567772804]⟩,⟨589396500,1644123579814872,0,362306104209203,[463008773157953,623522606122328]⟩,⟨196465500,944936904938705,1,1141508936747673,[]⟩,⟨130977000,1867147731295201,0,511455567861953,[]⟩,⟨1746360,833158018381499,0,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_137_0 : Correct (atWord R22_137 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W22_137_1 : Correct (atWord R22_137 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W22_137_2 : Correct (atWord R22_137 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_137_3 : Correct (atWord R22_137 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_137_4 : Correct (atWord R22_137 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_137_5 : Correct (atWord R22_137 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_6 : Correct (atWord R22_137 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_137_7 : Correct (atWord R22_137 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_137_8 : Correct (atWord R22_137 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_137_9 : Correct (atWord R22_137 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_137_10 : Correct (atWord R22_137 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_137_11 : Correct (atWord R22_137 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_12 : Correct (atWord R22_137 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_13 : Correct (atWord R22_137 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_137_14 : Correct (atWord R22_137 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_137_15 : Correct (atWord R22_137 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_137_16 : Correct (atWord R22_137 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_17 : Correct (atWord R22_137 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_18 : Correct (atWord R22_137 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_19 : Correct (atWord R22_137 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_20 : Correct (atWord R22_137 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_21 : Correct (atWord R22_137 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_137_22 : Correct (atWord R22_137 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_137 : wt ((2^4196162345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4196162345 (R22_137.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_137_0 (.step W22_137_1 (.step W22_137_2 (.step W22_137_3 (.step W22_137_4 (.step W22_137_5 (.step W22_137_6 (.step W22_137_7 (.step W22_137_8 (.step W22_137_9 (.step W22_137_10 (.step W22_137_11 (.step W22_137_12 (.step W22_137_13 (.step W22_137_14 (.step W22_137_15 (.step W22_137_16 (.step W22_137_17 (.step W22_137_18 (.step W22_137_19 (.step W22_137_20 (.step W22_137_21 (.step W22_137_22 (.nil _))))))))))))))))))))))))
private def R22_160 : RowInfo := ⟨2143861251406875,4900376345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1999719988115453,294,1697101625732467,[1261858756641217,27168996979342,2040435617983717,598182961984342,640234425579967,273009220997467,1312471515713092,466308614145592]⟩,⟨3536379000,2302691708154113,4,598401622140268,[2087099148720268,1046461359499018,901183571610268,172925663120893,2051898265097143,1763098120730893,1316568697404643,1737479750687143]⟩,⟨130977000,3154090996423068,1,1271554226469800,[]⟩,⟨1178793000,1468973350263167,0,2063995847980287,[]⟩,⟨196465500,114241880546154,0,965139734103686,[]⟩,⟨196465500,2340399933117577,1,203683364159661,[]⟩,⟨1768189500,3484912285850687,27,420186158731876,[842896137673788,1954862884787538,223361983217538,244064174569413,748262576749413]⟩,⟨1768189500,793358045230763,52,850613702619649,[677218406230343,1065182254892843,1654733454747218,124134680035343,1090528119186593]⟩,⟨589396500,1400681859997837,1,1214584600172150,[]⟩,⟨589396500,2082846214707100,0,2124962081717124,[]⟩,⟨196465500,3958161149553624,0,176601706392617,[]⟩,⟨196465500,2755517431671858,1,1043016597806391,[]⟩,⟨353637900,2187495466438108,1,1995683763929614,[]⟩,⟨1768189500,1587235784402705,11,1998116908899022,[192958017651554,254001844877804,16412098844054,2036205678906554,1795165838622179]⟩,⟨589396500,3091925983362373,1,1086207305982953,[]⟩,⟨196465500,2726847555458704,0,2032464262007673,[]⟩,⟨130977000,1143246529521450,0,149504966975078,[]⟩,⟨1746360,3561708701990249,1,432205208191800,[]⟩,⟨83160,3892549027736251,0,508397811673499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_160_0 : Correct (atWord R22_160 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_160_1 : Correct (atWord R22_160 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_160_2 : Correct (atWord R22_160 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_160_3 : Correct (atWord R22_160 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_4 : Correct (atWord R22_160 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_5 : Correct (atWord R22_160 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_6 : Correct (atWord R22_160 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_160_7 : Correct (atWord R22_160 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_160_8 : Correct (atWord R22_160 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_160_9 : Correct (atWord R22_160 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_10 : Correct (atWord R22_160 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_11 : Correct (atWord R22_160 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_12 : Correct (atWord R22_160 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_13 : Correct (atWord R22_160 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_160_14 : Correct (atWord R22_160 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_160_15 : Correct (atWord R22_160 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_16 : Correct (atWord R22_160 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_17 : Correct (atWord R22_160 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_18 : Correct (atWord R22_160 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_19 : Correct (atWord R22_160 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_20 : Correct (atWord R22_160 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_21 : Correct (atWord R22_160 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_160_22 : Correct (atWord R22_160 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_160 : wt ((2^4900376345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4900376345 (R22_160.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_160_0 (.step W22_160_1 (.step W22_160_2 (.step W22_160_3 (.step W22_160_4 (.step W22_160_5 (.step W22_160_6 (.step W22_160_7 (.step W22_160_8 (.step W22_160_9 (.step W22_160_10 (.step W22_160_11 (.step W22_160_12 (.step W22_160_13 (.step W22_160_14 (.step W22_160_15 (.step W22_160_16 (.step W22_160_17 (.step W22_160_18 (.step W22_160_19 (.step W22_160_20 (.step W22_160_21 (.step W22_160_22 (.nil _))))))))))))))))))))))))
private def R22_163 : RowInfo := ⟨2143861251406875,4992230345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,663287000225453,349,1028885131787467,[899908155754342,277750182208717,1372219124038717,236232361097467,890815610809342,1748653978459342,950520914826217,716889799374967]⟩,⟨3536379000,2525430539469113,40,709771037797768,[360873206029018,2076628454330893,1012552987267768,590560971836518,938204108522143,1874467536388393,1734204006120268,623785594112143]⟩,⟨130977000,982387391101819,1,185702423809175,[]⟩,⟨1178793000,3139514585125667,2,755405214004662,[511109342462784]⟩,⟨196465500,2620053732839904,0,74184408843686,[]⟩,⟨196465500,4233679999295076,1,1150323397248411,[]⟩,⟨1768189500,867731017899436,49,1255456776163126,[1177004384646288,1063907559527538,1170002016306288,578172421541913,2001168502896288]⟩,⟨1768189500,4134440514955763,39,377293686075274,[593691344487218,1287921086207843,346142820771593,40607618292218,1313266950501593]⟩,⟨589396500,1010888905196587,1,1019688122771525,[974073244126631]⟩,⟨589396500,3196540371282100,1,537947908597749,[1360030124717043]⟩,⟨196465500,2343304622519875,1,1513034694282617,[]⟩,⟨196465500,2421409184699359,0,875962474320141,[]⟩,⟨353637900,2632973129068108,1,74561343837739,[]⟩,⟨1768189500,3480515850580205,28,800895690580897,[1028228635082804,170474783134679,239150930159054,727615044930929,1711638776879054]⟩,⟨589396500,2535078905074873,3,807783766839203,[1005098304483227]⟩,⟨196465500,722198073623704,0,1030139521090173,[]⟩,⟨130977000,1421670068665200,1,288716736546953,[]⟩,⟨1746360,3171915747188999,0,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_163_0 : Correct (atWord R22_163 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_163_1 : Correct (atWord R22_163 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_163_2 : Correct (atWord R22_163 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_163_3 : Correct (atWord R22_163 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_163_4 : Correct (atWord R22_163 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_163_5 : Correct (atWord R22_163 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_6 : Correct (atWord R22_163 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_163_7 : Correct (atWord R22_163 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_163_8 : Correct (atWord R22_163 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_163_9 : Correct (atWord R22_163 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_163_10 : Correct (atWord R22_163 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_163_11 : Correct (atWord R22_163 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_12 : Correct (atWord R22_163 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_13 : Correct (atWord R22_163 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_163_14 : Correct (atWord R22_163 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_163_15 : Correct (atWord R22_163 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_163_16 : Correct (atWord R22_163 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_17 : Correct (atWord R22_163 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_18 : Correct (atWord R22_163 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_19 : Correct (atWord R22_163 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_20 : Correct (atWord R22_163 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_21 : Correct (atWord R22_163 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_163_22 : Correct (atWord R22_163 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_163 : wt ((2^4992230345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4992230345 (R22_163.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_163_0 (.step W22_163_1 (.step W22_163_2 (.step W22_163_3 (.step W22_163_4 (.step W22_163_5 (.step W22_163_6 (.step W22_163_7 (.step W22_163_8 (.step W22_163_9 (.step W22_163_10 (.step W22_163_11 (.step W22_163_12 (.step W22_163_13 (.step W22_163_14 (.step W22_163_15 (.step W22_163_16 (.step W22_163_17 (.step W22_163_18 (.step W22_163_19 (.step W22_163_20 (.step W22_163_21 (.step W22_163_22 (.nil _))))))))))))))))))))))))
private def R22_164 : RowInfo := ⟨2143861251406875,5022848345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1647050171866703,236,1520766717608092,[779257955458717,1075897661087467,1864100709859342,115582160801842,1688963089688092,96674312873092,829870714530592,1515037278253717]⟩,⟨3536379000,1170435982302863,159,32273759214643,[1214705392736518,1705397068805893,335055708684643,1444393158544018,566972722997143,1196970257805268,444174941420893,252554208587143]⟩,⟨130977000,3116967857870569,0,1252992657193550,[]⟩,⟨1178793000,837879994870667,3,1748449170284037,[47070110556534]⟩,⟨196465500,2026083515999905,0,1921060551830561,[]⟩,⟨196465500,3435532520416326,0,751249657809036,[]⟩,⟨1768189500,1424578096186936,27,1533880315306876,[2002994217439413,52302033971913,770928276866913,1404162254335038,989562977340663]⟩,⟨1768189500,3818893837259513,48,219520347227149,[565848990572843,647546946177218,624566359915343,12765264377843,672892810470968]⟩,⟨589396500,880957920262837,3,954722630304650,[203768119162256]⟩,⟨589396500,709290088264601,3,1438184018495874,[1295064632250168]⟩,⟨196465500,375778279237374,0,529271522641367,[]⟩,⟨196465500,880798934770609,0,105657349355766,[]⟩,⟨353637900,4210706517549358,1,863428038078364,[]⟩,⟨1768189500,1253127537430205,55,1831062785412772,[592031757090929,1571873263491554,1028017624399679,291418166939054,969176005829054]⟩,⟨589396500,920222378041123,2,355503322328,[1116467720140727]⟩,⟨196465500,53981579678705,0,696031274117673,[]⟩,⟨130977000,85237080775200,1,1764361494008828,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_164_0 : Correct (atWord R22_164 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_164_1 : Correct (atWord R22_164 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_164_2 : Correct (atWord R22_164 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_164_3 : Correct (atWord R22_164 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_164_4 : Correct (atWord R22_164 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_164_5 : Correct (atWord R22_164 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_6 : Correct (atWord R22_164 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_164_7 : Correct (atWord R22_164 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_164_8 : Correct (atWord R22_164 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_164_9 : Correct (atWord R22_164 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_164_10 : Correct (atWord R22_164 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_164_11 : Correct (atWord R22_164 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_12 : Correct (atWord R22_164 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_13 : Correct (atWord R22_164 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_164_14 : Correct (atWord R22_164 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_164_15 : Correct (atWord R22_164 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_164_16 : Correct (atWord R22_164 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_17 : Correct (atWord R22_164 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_18 : Correct (atWord R22_164 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_19 : Correct (atWord R22_164 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_20 : Correct (atWord R22_164 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_21 : Correct (atWord R22_164 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_164_22 : Correct (atWord R22_164 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_164 : wt ((2^5022848345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5022848345 (R22_164.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_164_0 (.step W22_164_1 (.step W22_164_2 (.step W22_164_3 (.step W22_164_4 (.step W22_164_5 (.step W22_164_6 (.step W22_164_7 (.step W22_164_8 (.step W22_164_9 (.step W22_164_10 (.step W22_164_11 (.step W22_164_12 (.step W22_164_13 (.step W22_164_14 (.step W22_164_15 (.step W22_164_16 (.step W22_164_17 (.step W22_164_18 (.step W22_164_19 (.step W22_164_20 (.step W22_164_21 (.step W22_164_22 (.nil _))))))))))))))))))))))))
private def R22_227 : RowInfo := ⟨2143861251406875,6951782345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3596014945872952,0,351387853204342,[]⟩,⟨3536379000,1560228937104113,1,227170236615268,[]⟩,⟨130977000,388417174261818,0,2032578566796050,[]⟩,⟨1178793000,1617465904473167,1,2138242125085287,[]⟩,⟨196465500,3195462380403654,1,361888732625561,[]⟩,⟨196465500,317188882006327,1,1335939090010911,[]⟩,⟨1768189500,2204164005789436,1,1923673270108126,[]⟩,⟨1768189500,1090343153650763,1,999106256829649,[]⟩,⟨589396500,1270750875064087,0,1149619107705275,[]⟩,⟨589396500,2658254862270850,0,268805154092124,[]⟩,⟨196465500,765571234038625,0,724168000041992,[]⟩,⟨196465500,2439970753975609,1,885243258958266,[]⟩,⟨353637900,702569924338109,0,1253220992879614,[]⟩,⟨1768189500,2422506401833954,1,271890966207772,[]⟩,⟨589396500,2089601242444873,0,585044935524203,[]⟩,⟨196465500,833567489281204,0,1085824228918923,[]⟩,⟨130977000,1644408899980201,0,400086152204453,[]⟩,⟨1746360,2002536882785249,1,1796480549996175,[]⟩,⟨83160,384412434525001,0,898190766474749,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_227_0 : Correct (atWord R22_227 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_1 : Correct (atWord R22_227 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_2 : Correct (atWord R22_227 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_3 : Correct (atWord R22_227 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_4 : Correct (atWord R22_227 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_5 : Correct (atWord R22_227 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_6 : Correct (atWord R22_227 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_7 : Correct (atWord R22_227 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_8 : Correct (atWord R22_227 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_9 : Correct (atWord R22_227 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_10 : Correct (atWord R22_227 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_11 : Correct (atWord R22_227 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_12 : Correct (atWord R22_227 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_13 : Correct (atWord R22_227 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_14 : Correct (atWord R22_227 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_15 : Correct (atWord R22_227 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_16 : Correct (atWord R22_227 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_17 : Correct (atWord R22_227 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_18 : Correct (atWord R22_227 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_19 : Correct (atWord R22_227 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_20 : Correct (atWord R22_227 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_21 : Correct (atWord R22_227 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_227_22 : Correct (atWord R22_227 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_227 : wt ((2^6951782345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6951782345 (R22_227.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_227_0 (.step W22_227_1 (.step W22_227_2 (.step W22_227_3 (.step W22_227_4 (.step W22_227_5 (.step W22_227_6 (.step W22_227_7 (.step W22_227_8 (.step W22_227_9 (.step W22_227_10 (.step W22_227_11 (.step W22_227_12 (.step W22_227_13 (.step W22_227_14 (.step W22_227_15 (.step W22_227_16 (.step W22_227_17 (.step W22_227_18 (.step W22_227_19 (.step W22_227_20 (.step W22_227_21 (.step W22_227_22 (.nil _))))))))))))))))))))))))
private def R23_70 : RowInfo := ⟨49308808782358125,2144756345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,50668154630442908,53,43182208958151217,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875]⟩,⟨3536379000,21455310647416668,45,26993313966030347,[18158511712748329,6144442673365204,43413028464855829,47026473931468954,13134655536748954,31018556422403329,36892333699628329,21689166058806454]⟩,⟨707275800,53172825171412561,5,6287775645470779,[22722742242407029,47935913242622029]⟩,⟨235758600,90836073448721921,0,44892908869900290,[]⟩,⟨1178793000,9003511968031459,1,27613243008939872,[]⟩,⟨196465500,91873900602025938,1,27137881485747297,[]⟩,⟨353637900,32349147154150221,1,12533195080186834,[]⟩,⟨353637900,13165135574686921,0,25407135862569605,[]⟩,⟨1768189500,95483274645907278,49,38269318033032997,[43714149393380497,22542713839677997,35267048478999247,15534910472422372,23542196060915497]⟩,⟨196465500,79351863190358459,0,42309277334172927,[]⟩,⟨117879300,81310118143192381,0,12870861515806514,[]⟩,⟨39293100,26154432473732130,0,48109286720475045,[]⟩,⟨1768189500,76434474330889688,33,12181719770295262,[30740841517849012,20397923305044637,1875286338000262,1294986701345887,14374869052204012]⟩,⟨1768189500,27745735766316829,12,20961109241106242,[14680969399684367,4645799006668742,25309893940740617,38422474943064992,27796429363898117]⟩,⟨353637900,89621086501006591,0,9276364191828844,[]⟩,⟨117879300,81823474005044020,0,25969067555278935,[]⟩,⟨392931000,33255107058182419,0,27212879594065022,[]⟩,⟨130977000,10930154424508349,1,26266198129176312,[]⟩,⟨1746360,39744293340717000,0,48104551109837024,[]⟩,⟨83160,97566610146389999,1,20994668500467375,[]⟩,⟨3960,81466727553461251,1,34413434558724374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_70_0 : Correct (atWord R23_70 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W23_70_1 : Correct (atWord R23_70 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W23_70_2 : Correct (atWord R23_70 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_70_3 : Correct (atWord R23_70 3) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_70_4 : Correct (atWord R23_70 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_5 : Correct (atWord R23_70 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_6 : Correct (atWord R23_70 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_7 : Correct (atWord R23_70 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_8 : Correct (atWord R23_70 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_70_9 : Correct (atWord R23_70 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_70_10 : Correct (atWord R23_70 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_11 : Correct (atWord R23_70 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_12 : Correct (atWord R23_70 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_70_13 : Correct (atWord R23_70 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_70_14 : Correct (atWord R23_70 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_70_15 : Correct (atWord R23_70 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_16 : Correct (atWord R23_70 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_17 : Correct (atWord R23_70 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_18 : Correct (atWord R23_70 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_19 : Correct (atWord R23_70 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_20 : Correct (atWord R23_70 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_21 : Correct (atWord R23_70 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_22 : Correct (atWord R23_70 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_70_23 : Correct (atWord R23_70 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_70 : wt ((2^2144756345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 2144756345 (R23_70.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_70_0 (.step W23_70_1 (.step W23_70_2 (.step W23_70_3 (.step W23_70_4 (.step W23_70_5 (.step W23_70_6 (.step W23_70_7 (.step W23_70_8 (.step W23_70_9 (.step W23_70_10 (.step W23_70_11 (.step W23_70_12 (.step W23_70_13 (.step W23_70_14 (.step W23_70_15 (.step W23_70_16 (.step W23_70_17 (.step W23_70_18 (.step W23_70_19 (.step W23_70_20 (.step W23_70_21 (.step W23_70_22 (.step W23_70_23 (.nil _)))))))))))))))))))))))))
private def R23_82 : RowInfo := ⟨49308808782358125,2512172345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,6732920153559158,565,42653204233778092,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875,46622351722196250,40928944100859375]⟩,⟨3536379000,58485641353535418,1469,30501450559241597,[18854570560607704,11434489917096454,34308578734855204,37003226522293954,35575592791735204,24057967943809579,33300670044673954,14116045794096454,16223189415983329,12753423114463954]⟩,⟨707275800,16309548588780060,0,719304862595779,[29711173074915154]⟩,⟨235758600,5638470470734421,0,10869552386534040,[]⟩,⟨1178793000,77829810844366459,1,17005306167562997,[]⟩,⟨196465500,24718142960553438,1,17142476430486672,[]⟩,⟨353637900,39643843879716470,2,37619155957038709,[28635357462729334]⟩,⟨353637900,51030736898236921,3,18613601507462105,[37371163002806480]⟩,⟨1768189500,10007248128776029,16,40552391054011747,[1894933813989247,10431289886924872,41837844002791747,35887671183830497]⟩,⟨196465500,2339912263197209,0,5947163121999177,[]⟩,⟨117879300,45449166301477380,1,44249194377307139,[]⟩,⟨39293100,3991918757889631,1,9157833594264420,[]⟩,⟨1768189500,77603853195293438,15,47068189225007137,[9886918435982137,29558057742874012,2459975770202137,25462149899023387]⟩,⟨1768189500,69008104267420579,30,5146652217741242,[32555760612713117,32014832904499367,45941078191292492,17707763630769992]⟩,⟨353637900,10827224923325341,1,27763687190973844,[43151409308908219]⟩,⟨117879300,45628413916356520,0,12159260013748935,[]⟩,⟨392931000,679552978363668,0,34507576319631272,[]⟩,⟨130977000,96350496233810848,1,41106172765538187,[]⟩,⟨1746360,27660711741878250,0,16336425293535149,[]⟩,⟨83160,76127997632321249,0,5987639740619250,[]⟩,⟨3960,42877225028137501,1,17262544547469374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_82_0 : Correct (atWord R23_82 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W23_82_1 : Correct (atWord R23_82 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W23_82_2 : Correct (atWord R23_82 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_82_3 : Correct (atWord R23_82 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_82_4 : Correct (atWord R23_82 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_5 : Correct (atWord R23_82 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_6 : Correct (atWord R23_82 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_82_7 : Correct (atWord R23_82 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_82_8 : Correct (atWord R23_82 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W23_82_9 : Correct (atWord R23_82 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_82_10 : Correct (atWord R23_82 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_11 : Correct (atWord R23_82 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_12 : Correct (atWord R23_82 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W23_82_13 : Correct (atWord R23_82 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W23_82_14 : Correct (atWord R23_82 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_82_15 : Correct (atWord R23_82 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_82_16 : Correct (atWord R23_82 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_17 : Correct (atWord R23_82 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_18 : Correct (atWord R23_82 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_19 : Correct (atWord R23_82 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_20 : Correct (atWord R23_82 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_21 : Correct (atWord R23_82 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_22 : Correct (atWord R23_82 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_82_23 : Correct (atWord R23_82 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_82 : wt ((2^2512172345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 2512172345 (R23_82.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_82_0 (.step W23_82_1 (.step W23_82_2 (.step W23_82_3 (.step W23_82_4 (.step W23_82_5 (.step W23_82_6 (.step W23_82_7 (.step W23_82_8 (.step W23_82_9 (.step W23_82_10 (.step W23_82_11 (.step W23_82_12 (.step W23_82_13 (.step W23_82_14 (.step W23_82_15 (.step W23_82_16 (.step W23_82_17 (.step W23_82_18 (.step W23_82_19 (.step W23_82_20 (.step W23_82_21 (.step W23_82_22 (.step W23_82_23 (.nil _)))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G1722 (r : ℕ) (hr : r ∈ ([1593632345, 2022284345, 2052902345, 4196162345, 4900376345, 4992230345, 5022848345, 6951782345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_52
  · exact c22_66
  · exact c22_67
  · exact c22_137
  · exact c22_160
  · exact c22_163
  · exact c22_164
  · exact c22_227

set_option maxRecDepth 8192 in
theorem finite_G1723 (r : ℕ) (hr : r ∈ ([2144756345, 2512172345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact c23_70
  · exact c23_82

end PascalCertified17
