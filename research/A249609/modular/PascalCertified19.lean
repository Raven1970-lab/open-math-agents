import PascalCertCommon

namespace PascalCertified19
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
private def R22_48 : RowInfo := ⟨2143861251406875,1471160345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3299029837452952,28,202895298994342,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750]⟩,⟨3536379000,3991794512292862,4,1442953024209643,[1261893421365851,1751856656817101,216502308947726,1265762736190226,665855051378351]⟩,⟨130977000,4193538875893068,0,1791278166204800,[]⟩,⟨1178793000,1988697289998166,1,179996566440912,[359788958237787,1048118857905912,508072978229037]⟩,⟨196465500,2323068624419904,1,2069553106040561,[]⟩,⟨196465500,1690745008448827,1,2022717153232161,[]⟩,⟨1768189500,1146154557043186,37,1394668545735001,[518068675339413,1630035422453163,2042395772290038,2063097963641913,423435114415038]⟩,⟨1768189500,1832805924700762,36,1370337642354649,[1651700793233468,2039664641895968,485354590343468,1098617067038468,2065010506189718]⟩,⟨589396500,3089784664136587,0,2059136002241525,[1660851307347881]⟩,⟨589396500,1952915229773351,2,2059996589250249,[255616752780168]⟩,⟨196465500,1359541450878624,0,1021153108461992,[]⟩,⟨196465500,3794965311141859,0,1562740537541391,[]⟩,⟨353637900,1277978571901858,0,1540925316661489,[]⟩,⟨1768189500,2366821694005204,26,244048612293397,[1882060821790304,1943104649016554,1705514902982804,1581447231638429,1340407391354054]⟩,⟨589396500,3871511892964873,3,1476000260784203,[1060783012311977]⟩,⟨196465500,388089826651204,1,863085397603923,[]⟩,⟨130977000,753453574720201,0,2098469740981328,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_48_0 : Correct (atWord R22_48 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_48_1 : Correct (atWord R22_48 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_48_2 : Correct (atWord R22_48 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_48_3 : Correct (atWord R22_48 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_48_4 : Correct (atWord R22_48 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_48_5 : Correct (atWord R22_48 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_6 : Correct (atWord R22_48 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_48_7 : Correct (atWord R22_48 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_48_8 : Correct (atWord R22_48 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_48_9 : Correct (atWord R22_48 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_48_10 : Correct (atWord R22_48 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_48_11 : Correct (atWord R22_48 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_12 : Correct (atWord R22_48 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_13 : Correct (atWord R22_48 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_48_14 : Correct (atWord R22_48 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_48_15 : Correct (atWord R22_48 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_48_16 : Correct (atWord R22_48 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_17 : Correct (atWord R22_48 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_18 : Correct (atWord R22_48 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_19 : Correct (atWord R22_48 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_20 : Correct (atWord R22_48 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_21 : Correct (atWord R22_48 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_48_22 : Correct (atWord R22_48 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_48 : wt ((2^1471160345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1471160345 (R22_48.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_48_0 (.step W22_48_1 (.step W22_48_2 (.step W22_48_3 (.step W22_48_4 (.step W22_48_5 (.step W22_48_6 (.step W22_48_7 (.step W22_48_8 (.step W22_48_9 (.step W22_48_10 (.step W22_48_11 (.step W22_48_12 (.step W22_48_13 (.step W22_48_14 (.step W22_48_15 (.step W22_48_16 (.step W22_48_17 (.step W22_48_18 (.step W22_48_19 (.step W22_48_20 (.step W22_48_21 (.step W22_48_22 (.nil _))))))))))))))))))))))))
private def R22_49 : RowInfo := ⟨2143861251406875,1501778345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,4282793009094202,92,694776884814967,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625]⟩,⟨3536379000,2636799955126613,91,765455745626518,[1141243221070226,406142884288976,708383894768351,1145112535894601,1464002530257101,2069442257807726]⟩,⟨130977000,2040396839848069,0,714707148182300,[]⟩,⟨1178793000,3974785202556916,11,1173040522720287,[1046567021459037,1122365135010912,1501116934508412]⟩,⟨196465500,1729098407579905,0,1772567997620561,[]⟩,⟨196465500,892597529570077,1,1623643413792786,[]⟩,⟨1768189500,1703001635330686,37,1673092084878751,[1344058508132538,618429896897538,1643322032850663,745226545028163,1555690840266288,245078504293788]⟩,⟨1768189500,1517259247004512,37,1212564303506524,[1623858439319093,1399290501865343,763778129487218,1070774713124093,1424636366159093,973432525688468]⟩,⟨589396500,2959853679202837,3,1994170509774650,[890546182383506]⟩,⟨589396500,3753387449569600,2,816371447741499,[190651260313293]⟩,⟨196465500,3679737610409874,1,37389936820742,[]⟩,⟨196465500,2254355061213109,0,792435412577016,[]⟩,⟨353637900,2855711960383108,0,185930759495239,[]⟩,⟨1768189500,139433380855205,63,1274215707125272,[1445863943798429,1200641877966554,350520345816554,1145250353646554,597944620304054,486175424125304]⟩,⟨589396500,2256655365931122,3,668571997267328,[1172152427969477]⟩,⟨196465500,4007595835519955,0,528977150631423,[]⟩,⟨130977000,3704743089643951,1,1430253247036328,[]⟩,⟨1746360,833158018381499,0,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_49_0 : Correct (atWord R22_49 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_49_1 : Correct (atWord R22_49 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_49_2 : Correct (atWord R22_49 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_49_3 : Correct (atWord R22_49 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_49_4 : Correct (atWord R22_49 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_49_5 : Correct (atWord R22_49 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_6 : Correct (atWord R22_49 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_49_7 : Correct (atWord R22_49 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_49_8 : Correct (atWord R22_49 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_49_9 : Correct (atWord R22_49 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_49_10 : Correct (atWord R22_49 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_49_11 : Correct (atWord R22_49 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_12 : Correct (atWord R22_49 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_13 : Correct (atWord R22_49 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_49_14 : Correct (atWord R22_49 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_49_15 : Correct (atWord R22_49 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_49_16 : Correct (atWord R22_49 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_17 : Correct (atWord R22_49 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_18 : Correct (atWord R22_49 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_19 : Correct (atWord R22_49 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_20 : Correct (atWord R22_49 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_21 : Correct (atWord R22_49 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_49_22 : Correct (atWord R22_49 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_49 : wt ((2^1501778345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1501778345 (R22_49.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_49_0 (.step W22_49_1 (.step W22_49_2 (.step W22_49_3 (.step W22_49_4 (.step W22_49_5 (.step W22_49_6 (.step W22_49_7 (.step W22_49_8 (.step W22_49_9 (.step W22_49_10 (.step W22_49_11 (.step W22_49_12 (.step W22_49_13 (.step W22_49_14 (.step W22_49_15 (.step W22_49_16 (.step W22_49_17 (.step W22_49_18 (.step W22_49_19 (.step W22_49_20 (.step W22_49_21 (.step W22_49_22 (.nil _))))))))))))))))))))))))
private def R22_87 : RowInfo := ⟨2143861251406875,2665262345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3076291006137953,1500,91525883336842,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750]⟩,⟨3536379000,2599676816574113,1806,746894176350268,[844258112650226,721689561985226,105132893290226,848127427474601,1779549207953351,1466191256329601,419032158372101,168444546537101,313905798255851,1445910483970226]⟩,⟨130977000,1687727023599318,1,538372240057925,[]⟩,⟨1178793000,2267120829141916,3,319208336012787,[1476310944827784]⟩,⟨196465500,596842681728655,0,1206440134694936,[]⟩,⟨196465500,577050851873827,0,1465870074944661,[]⟩,⟨1768189500,1424578096186936,7,1533880315306876,[1935844828490626,319738938328126,111023185237501]⟩,⟨1768189500,2389653002988263,14,1648761181498399,[1991877484712149,430564069745899,694354759779649]⟩,⟨589396500,2310198754534086,3,1669343047440275,[1633008953433506]⟩,⟨589396500,3567771756807100,3,723563601360249,[2009685049385793]⟩,⟨196465500,1805019113508624,0,1243891939776992,[]⟩,⟨196465500,3739280603313109,1,1534898183627016,[]⟩,⟨353637900,2781465683278108,0,148807620942739,[]⟩,⟨1768189500,1253127537430205,11,1831062785412772,[1679124166334647,681651364700272,334731365079022]⟩,⟨589396500,920222378041123,2,355503322328,[1116467720140727]⟩,⟨196465500,53981579678705,0,696031274117673,[]⟩,⟨130977000,85237080775200,1,1764361494008828,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_87_0 : Correct (atWord R22_87 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W22_87_1 : Correct (atWord R22_87 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W22_87_2 : Correct (atWord R22_87 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_87_3 : Correct (atWord R22_87 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_87_4 : Correct (atWord R22_87 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_87_5 : Correct (atWord R22_87 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_6 : Correct (atWord R22_87 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_87_7 : Correct (atWord R22_87 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_87_8 : Correct (atWord R22_87 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_87_9 : Correct (atWord R22_87 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_87_10 : Correct (atWord R22_87 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_87_11 : Correct (atWord R22_87 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_12 : Correct (atWord R22_87 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_13 : Correct (atWord R22_87 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_87_14 : Correct (atWord R22_87 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_87_15 : Correct (atWord R22_87 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_87_16 : Correct (atWord R22_87 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_17 : Correct (atWord R22_87 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_18 : Correct (atWord R22_87 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_19 : Correct (atWord R22_87 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_20 : Correct (atWord R22_87 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_21 : Correct (atWord R22_87 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_87_22 : Correct (atWord R22_87 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_87 : wt ((2^2665262345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2665262345 (R22_87.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_87_0 (.step W22_87_1 (.step W22_87_2 (.step W22_87_3 (.step W22_87_4 (.step W22_87_5 (.step W22_87_6 (.step W22_87_7 (.step W22_87_8 (.step W22_87_9 (.step W22_87_10 (.step W22_87_11 (.step W22_87_12 (.step W22_87_13 (.step W22_87_14 (.step W22_87_15 (.step W22_87_16 (.step W22_87_17 (.step W22_87_18 (.step W22_87_19 (.step W22_87_20 (.step W22_87_21 (.step W22_87_22 (.nil _))))))))))))))))))))))))
private def R22_125 : RowInfo := ⟨2143861251406875,3828746345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1869789003181702,5306,1632136133265592,[1196893264174342,2106064755919342,1975470125516842,533217469517467,575268933113092,208043728530592,1247506023246217,401343121678717,1578764801501842,364263387345592,840413437112467,542011744787467]⟩,⟨3536379000,2562553678021613,3768,728332607074018,[73168882247143,1176392344432768,1031114556544018,302856648054643,37967998624018,1893029105664643,1446499682338393,1867410735620893,697980458372143,1778143410379018,337613470374643,1223844971921518]⟩,⟨130977000,1335057207350569,1,362037331933550,[]⟩,⟨1178793000,559456455726917,12,1609237400712162,[1789029792509037,333498440770287,1937313812500287]⟩,⟨196465500,3752309458691154,0,640312271769311,[]⟩,⟨196465500,261504174177576,0,1308096736096536,[]⟩,⟨1768189500,1146154557043187,1,1394668545735001,[1947309509610663]⟩,⟨1768189500,3262046758972013,0,2084958059490274,[1651700793233468]⟩,⟨589396500,1660543829865336,2,1344515585105900,[231610473076631]⟩,⟨589396500,3382156064044601,3,630755754978999,[1684857587051418]⟩,⟨196465500,4218023119421125,0,306532691326367,[]⟩,⟨196465500,936483642599359,1,133499703270141,[]⟩,⟨353637900,2707219406173109,0,111684482390239,[195925011541554]⟩,⟨1768189500,2366821694005204,3,244048612293397,[452819987519054]⟩,⟨589396500,3871511892964873,3,1476000260784203,[1060783012311977]⟩,⟨196465500,388089826651204,1,863085397603923,[]⟩,⟨130977000,753453574720201,0,2098469740981328,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_125_0 : Correct (atWord R22_125 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W22_125_1 : Correct (atWord R22_125 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W22_125_2 : Correct (atWord R22_125 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_125_3 : Correct (atWord R22_125 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_125_4 : Correct (atWord R22_125 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_125_5 : Correct (atWord R22_125 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_6 : Correct (atWord R22_125 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_125_7 : Correct (atWord R22_125 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_125_8 : Correct (atWord R22_125 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_125_9 : Correct (atWord R22_125 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_125_10 : Correct (atWord R22_125 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_125_11 : Correct (atWord R22_125 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_12 : Correct (atWord R22_125 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_125_13 : Correct (atWord R22_125 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_125_14 : Correct (atWord R22_125 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_125_15 : Correct (atWord R22_125 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_125_16 : Correct (atWord R22_125 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_17 : Correct (atWord R22_125 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_18 : Correct (atWord R22_125 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_19 : Correct (atWord R22_125 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_20 : Correct (atWord R22_125 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_21 : Correct (atWord R22_125 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_125_22 : Correct (atWord R22_125 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_125 : wt ((2^3828746345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3828746345 (R22_125.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_125_0 (.step W22_125_1 (.step W22_125_2 (.step W22_125_3 (.step W22_125_4 (.step W22_125_5 (.step W22_125_6 (.step W22_125_7 (.step W22_125_8 (.step W22_125_9 (.step W22_125_10 (.step W22_125_11 (.step W22_125_12 (.step W22_125_13 (.step W22_125_14 (.step W22_125_15 (.step W22_125_16 (.step W22_125_17 (.step W22_125_18 (.step W22_125_19 (.step W22_125_20 (.step W22_125_21 (.step W22_125_22 (.nil _))))))))))))))))))))))))
private def R22_159 : RowInfo := ⟨2143861251406875,4869758345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1015956816474202,245,1205220039911842,[1382508956936842,1372882769507467,1548554032163092,718833162279967,1985948198108092,1924988886583717,1433121716008717,1812022386673717]⟩,⟨3536379000,3657686265320363,487,1275898900723393,[1233266962012768,1417692745024018,1578680850193393,1462954727820268,279268399215268,296734147907143,462736510697143,2108711136212143]⟩,⟨130977000,1019510529654318,1,204263993085425,[]⟩,⟨1178793000,3770607940518166,1,1070951891700912,[]⟩,⟨196465500,708212097386155,0,1262124842523686,[]⟩,⟨196465500,3138547411996326,1,602757103599036,[]⟩,⟨1768189500,2928065207563186,45,141762619588126,[16906304880663,822607158936288,622435722656913,1561935593183163,1759868102305038]⟩,⟨1768189500,1108904722927012,8,1008387041467774,[705060760144718,1705556394923468,1376309915603468,151977033949718,1730902259217218]⟩,⟨589396500,1530612844931586,0,1279550092639025,[]⟩,⟨589396500,282373994910851,1,1224725971818999,[]⟩,⟨196465500,1637964990022375,1,1160364878033867,[]⟩,⟨196465500,8405178786859,1,1813321722770766,[]⟩,⟨353637900,609762077956859,0,1206817069688989,[]⟩,⟨1768189500,3814624097552704,39,967949814067147,[629154895643429,996464615927804,1371406656010304,328541305491554,393767358265304]⟩,⟨589396500,419060007582372,1,1893635569499828,[]⟩,⟨196465500,3395064049403704,1,222711257573298,[]⟩,⟨130977000,2479679517411450,0,817721460920078,[]⟩,⟨1746360,833158018381499,1,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_159_0 : Correct (atWord R22_159 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_159_1 : Correct (atWord R22_159 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_159_2 : Correct (atWord R22_159 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_159_3 : Correct (atWord R22_159 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_4 : Correct (atWord R22_159 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_5 : Correct (atWord R22_159 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_6 : Correct (atWord R22_159 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_159_7 : Correct (atWord R22_159 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_159_8 : Correct (atWord R22_159 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_159_9 : Correct (atWord R22_159 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_10 : Correct (atWord R22_159 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_11 : Correct (atWord R22_159 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_12 : Correct (atWord R22_159 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_13 : Correct (atWord R22_159 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_159_14 : Correct (atWord R22_159 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_159_15 : Correct (atWord R22_159 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_16 : Correct (atWord R22_159 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_17 : Correct (atWord R22_159 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_18 : Correct (atWord R22_159 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_19 : Correct (atWord R22_159 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_20 : Correct (atWord R22_159 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_21 : Correct (atWord R22_159 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_159_22 : Correct (atWord R22_159 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_159 : wt ((2^4869758345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4869758345 (R22_159.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_159_0 (.step W22_159_1 (.step W22_159_2 (.step W22_159_3 (.step W22_159_4 (.step W22_159_5 (.step W22_159_6 (.step W22_159_7 (.step W22_159_8 (.step W22_159_9 (.step W22_159_10 (.step W22_159_11 (.step W22_159_12 (.step W22_159_13 (.step W22_159_14 (.step W22_159_15 (.step W22_159_16 (.step W22_159_17 (.step W22_159_18 (.step W22_159_19 (.step W22_159_20 (.step W22_159_21 (.step W22_159_22 (.nil _))))))))))))))))))))))))
private def R22_181 : RowInfo := ⟨2143861251406875,5543354345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1220134078512952,19,1307308670931217,[872065801839967,1781237293584967,1650642663182467,208390007183092,250441470778717,2027077517603092]⟩,⟨3536379000,3861863527359112,61,1377987531742768,[722823806915893,1826047269101518,1680769481212768,952511572723393,687622923292768,398822778926518]⟩,⟨130977000,815333267615569,1,102175362066050,[]⟩,⟨1178793000,299594485859417,13,1479306415778412,[733848173777784,293950955213409,1060581132919659]⟩,⟨196465500,504034835347404,0,1160036211504311,[]⟩,⟨196465500,2730192887918826,1,398579841560286,[]⟩,⟨1768189500,2315533421446936,107,1979357977936876,[1462524811946251,152684814841876,556500847867501,1488783563840626,819130477224376,648522253593751]⟩,⟨1768189500,2742322819237012,124,1825096089622774,[330617034487774,1525696657044649,870689667904024,603317916065899,219370485894649,2047938969257149]⟩,⟨589396500,2959853679202836,2,1994170509774650,[1818127139325275]⟩,⟨589396500,1303260305104600,0,1735169126915874,[1294897695405249]⟩,⟨196465500,1229610465944874,0,956187615995117,[]⟩,⟨196465500,416759702864359,0,2017498984809516,[]⟩,⟨353637900,1018116602034359,1,1410994331727739,[]⟩,⟨1768189500,1977028739203955,114,49152134892772,[1428542981105272,1349867858645272,696681965965897,410820524729647,114338001834022,1332205271883397]⟩,⟨589396500,3481718938163622,1,1281103783383578,[156742880099828]⟩,⟨196465500,1557468691054954,0,1447774829805798,[]⟩,⟨130977000,3092211303527700,0,1123987353978203,[]⟩,⟨1746360,833158018381499,1,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_181_0 : Correct (atWord R22_181 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_181_1 : Correct (atWord R22_181 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_181_2 : Correct (atWord R22_181 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_181_3 : Correct (atWord R22_181 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_181_4 : Correct (atWord R22_181 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_181_5 : Correct (atWord R22_181 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_6 : Correct (atWord R22_181 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_181_7 : Correct (atWord R22_181 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_181_8 : Correct (atWord R22_181 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_181_9 : Correct (atWord R22_181 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_181_10 : Correct (atWord R22_181 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_181_11 : Correct (atWord R22_181 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_12 : Correct (atWord R22_181 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_13 : Correct (atWord R22_181 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_181_14 : Correct (atWord R22_181 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_181_15 : Correct (atWord R22_181 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_181_16 : Correct (atWord R22_181 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_17 : Correct (atWord R22_181 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_18 : Correct (atWord R22_181 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_19 : Correct (atWord R22_181 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_20 : Correct (atWord R22_181 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_21 : Correct (atWord R22_181 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_181_22 : Correct (atWord R22_181 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_181 : wt ((2^5543354345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5543354345 (R22_181.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_181_0 (.step W22_181_1 (.step W22_181_2 (.step W22_181_3 (.step W22_181_4 (.step W22_181_5 (.step W22_181_6 (.step W22_181_7 (.step W22_181_8 (.step W22_181_9 (.step W22_181_10 (.step W22_181_11 (.step W22_181_12 (.step W22_181_13 (.step W22_181_14 (.step W22_181_15 (.step W22_181_16 (.step W22_181_17 (.step W22_181_18 (.step W22_181_19 (.step W22_181_20 (.step W22_181_21 (.step W22_181_22 (.nil _))))))))))))))))))))))))
private def R22_206 : RowInfo := ⟨2143861251406875,6308804345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,87878352661702,11,741180808005592,[2143533297263092,296311751484967,1084514800256842]⟩,⟨3536379000,1057117899112,3,1591445578419643,[630015960534643,1120707636604018,1894227527889643]⟩,⟨130977000,2727174903069318,0,1058096179792925,[]⟩,⟨1178793000,2786844768876917,11,579070305880287,[1677660376851537,2059724383461537,907146717668412]⟩,⟨196465500,2805669425602404,1,166992255224936,[]⟩,⟨196465500,4215118430018827,0,1141042612610286,[]⟩,⟨1768189500,3373542870193187,3,364501450903126,[766465964086876,1294221325331251,1085505572240626]⟩,⟨1768189500,3429100882458263,5,24623869826524,[367740173040274,950288009480899,1214078699514649]⟩,⟨589396500,3999301558672837,3,370033198102775,[8871641761631]⟩,⟨589396500,3437840771873350,0,658598108893374,[710375200048293]⟩,⟨196465500,3494121917647375,1,2088443341846367,[]⟩,⟨196465500,491005979969359,0,2054622123362016,[]⟩,⟨353637900,1871948788741858,1,1837910425081489,[]⟩,⟨1768189500,2032713447032704,3,76994488807147,[2068917121135897,1071444319501522,724524319880272]⟩,⟨589396500,1699808287643622,2,390148458123578,[1506260674941977]⟩,⟨196465500,2002946353684955,1,1670513661120798,[]⟩,⟨130977000,3983166628787700,0,1569465016608203,[]⟩,⟨1746360,443365063580248,0,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_206_0 : Correct (atWord R22_206 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_206_1 : Correct (atWord R22_206 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_206_2 : Correct (atWord R22_206 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_206_3 : Correct (atWord R22_206 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_206_4 : Correct (atWord R22_206 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_206_5 : Correct (atWord R22_206 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_6 : Correct (atWord R22_206 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_206_7 : Correct (atWord R22_206 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_206_8 : Correct (atWord R22_206 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_206_9 : Correct (atWord R22_206 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_206_10 : Correct (atWord R22_206 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_206_11 : Correct (atWord R22_206 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_12 : Correct (atWord R22_206 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_13 : Correct (atWord R22_206 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_206_14 : Correct (atWord R22_206 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_206_15 : Correct (atWord R22_206 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_206_16 : Correct (atWord R22_206 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_17 : Correct (atWord R22_206 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_18 : Correct (atWord R22_206 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_19 : Correct (atWord R22_206 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_20 : Correct (atWord R22_206 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_21 : Correct (atWord R22_206 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_206_22 : Correct (atWord R22_206 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_206 : wt ((2^6308804345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6308804345 (R22_206.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_206_0 (.step W22_206_1 (.step W22_206_2 (.step W22_206_3 (.step W22_206_4 (.step W22_206_5 (.step W22_206_6 (.step W22_206_7 (.step W22_206_8 (.step W22_206_9 (.step W22_206_10 (.step W22_206_11 (.step W22_206_12 (.step W22_206_13 (.step W22_206_14 (.step W22_206_15 (.step W22_206_16 (.step W22_206_17 (.step W22_206_18 (.step W22_206_19 (.step W22_206_20 (.step W22_206_21 (.step W22_206_22 (.nil _))))))))))))))))))))))))
private def R23_122 : RowInfo := ⟨49308808782358125,3736892345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,97536117052974159,196,13019658884244967,[35860623887571217,42588847347420592,24082299133530592,18046058081659342,32482606518986842,876260222475592,20904207886794967,34452541958959342,15110148803888092,35027994010742467,13452999760324342,46231314518276842,19905543215415592]⟩,⟨3536379000,77585496138796668,2452,25044349192024097,[18957499827356597,58950471152222,9218338306339097,42363500081242847,19734866718639722,27525021075088472,32080517436307847,12527509798751597,26188166342124722,41124192897127847,18489055605217847,21652401835100972,31264423680330347]⟩,⟨707275800,72087064263911311,2,41471230208602654,[33711191253947029,42692269922081404]⟩,⟨235758600,11782349901173170,1,11797630850346540,[]⟩,⟨1178793000,21402640244566459,4,44532113404241747,[23822357293097372,28533243954223622,17595482976034247]⟩,⟨196465500,82426061840414688,1,39564852116196672,[]⟩,⟨353637900,95402797985571471,1,18333685479014959,[]⟩,⟨353637900,15745193704085670,1,37416471184303355,[]⟩,⟨1768189500,85255849974693528,1,43874911954460497,[]⟩,⟨196465500,68641837717962208,1,15515652083906052,[]⟩,⟨117879300,24530277727143630,0,33789750090140264,[]⟩,⟨39293100,35880694774487130,1,48684695368038795,[]⟩,⟨1768189500,42912280217982188,1,14715373976503387,[]⟩,⟨1768189500,23606505817713078,0,44617829283686867,[]⟩,⟨353637900,71189448209690341,0,6492128800391344,[]⟩,⟨117879300,33600517025346521,0,12576895322464560,[]⟩,⟨392931000,42164660310782418,0,48818546231620022,[]⟩,⟨130977000,18057797026588348,1,4103684413333812,[]⟩,⟨1746360,88858205645674500,0,34072004736992024,[]⟩,⟨83160,3236715084487499,1,33857836008908625,[]⟩,⟨3960,72891282547833750,1,8687099541841874,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_122_0 : Correct (atWord R23_122 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W23_122_1 : Correct (atWord R23_122 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W23_122_2 : Correct (atWord R23_122 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_122_3 : Correct (atWord R23_122 3) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_122_4 : Correct (atWord R23_122 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_122_5 : Correct (atWord R23_122 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_122_6 : Correct (atWord R23_122 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_7 : Correct (atWord R23_122 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_8 : Correct (atWord R23_122 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_9 : Correct (atWord R23_122 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_10 : Correct (atWord R23_122 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_11 : Correct (atWord R23_122 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_12 : Correct (atWord R23_122 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_13 : Correct (atWord R23_122 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_14 : Correct (atWord R23_122 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_15 : Correct (atWord R23_122 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_16 : Correct (atWord R23_122 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_17 : Correct (atWord R23_122 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_18 : Correct (atWord R23_122 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_19 : Correct (atWord R23_122 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_20 : Correct (atWord R23_122 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_21 : Correct (atWord R23_122 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_22 : Correct (atWord R23_122 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_122_23 : Correct (atWord R23_122 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_122 : wt ((2^3736892345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 3736892345 (R23_122.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_122_0 (.step W23_122_1 (.step W23_122_2 (.step W23_122_3 (.step W23_122_4 (.step W23_122_5 (.step W23_122_6 (.step W23_122_7 (.step W23_122_8 (.step W23_122_9 (.step W23_122_10 (.step W23_122_11 (.step W23_122_12 (.step W23_122_13 (.step W23_122_14 (.step W23_122_15 (.step W23_122_16 (.step W23_122_17 (.step W23_122_18 (.step W23_122_19 (.step W23_122_20 (.step W23_122_21 (.step W23_122_22 (.step W23_122_23 (.nil _)))))))))))))))))))))))))
private def R23_145 : RowInfo := ⟨49308808782358125,4441106345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,60134554961330408,1138,41483825369374342,[35229530532178717,18069014333494342,5381518087708717,23846548480487467,27257524767722467,40059732964639342,3122224520147467,7788847693626217,39286592786203717,21533733146908717]⟩,⟨3536379000,63163156811150419,47,22120902031014722,[46048110186043472,18574115824211597,2007168642515972,7282134149130347,48969338328733472,3162961400010347,44164099035146597,35330397654624722,31840164186742847,44632329490339097]⟩,⟨707275800,47882777927681311,0,5786613275012029,[]⟩,⟨235758600,53583003911288171,1,11259345341335290,[]⟩,⟨1178793000,18971074669377708,0,19733856851171747,[3005557349782997]⟩,⟨196465500,47326134339025938,1,17727165862688547,[]⟩,⟨353637900,74725209811828970,0,48728255168874334,[]⟩,⟨353637900,56877631220255670,1,45119522433947105,[]⟩,⟨1768189500,70425156122969779,14,2157785006088622,[5759812524522210,563780587808460,14318914786349085]⟩,⟨196465500,68604714579409708,0,43367286782919177,[]⟩,⟨117879300,54414404261906130,0,48731813357521514,[]⟩,⟨39293100,48428315605232130,1,3505835749646295,[]⟩,⟨1768189500,91246606613337188,11,43170259676994637,[39240392714078565,29049157229669190,4868621579477940]⟩,⟨1768189500,91616095645893078,13,5731341649943117,[33562593394524844,21817233878098594,26738223971046094]⟩,⟨353637900,67736996324307841,1,32636099125989469,[]⟩,⟨117879300,76422057345655270,1,10405191717143310,[]⟩,⟨392931000,32252782317264919,2,39574884732047522,[31112757257704397]⟩,⟨130977000,23849006640778349,0,47732652997159437,[]⟩,⟨1746360,42472844024325751,1,47324965200234524,[]⟩,⟨83160,28963050101369998,0,12419223494839875,[]⟩,⟨3960,64315837542206251,0,32269573307317499,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_145_0 : Correct (atWord R23_145 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W23_145_1 : Correct (atWord R23_145 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W23_145_2 : Correct (atWord R23_145 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_145_3 : Correct (atWord R23_145 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_4 : Correct (atWord R23_145 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_145_5 : Correct (atWord R23_145 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_145_6 : Correct (atWord R23_145 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_7 : Correct (atWord R23_145 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_8 : Correct (atWord R23_145 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_145_9 : Correct (atWord R23_145 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_145_10 : Correct (atWord R23_145 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_11 : Correct (atWord R23_145 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_12 : Correct (atWord R23_145 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_145_13 : Correct (atWord R23_145 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_145_14 : Correct (atWord R23_145 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_145_15 : Correct (atWord R23_145 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_16 : Correct (atWord R23_145 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_145_17 : Correct (atWord R23_145 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_145_18 : Correct (atWord R23_145 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_19 : Correct (atWord R23_145 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_20 : Correct (atWord R23_145 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_21 : Correct (atWord R23_145 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_22 : Correct (atWord R23_145 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_145_23 : Correct (atWord R23_145 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_145 : wt ((2^4441106345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 4441106345 (R23_145.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_145_0 (.step W23_145_1 (.step W23_145_2 (.step W23_145_3 (.step W23_145_4 (.step W23_145_5 (.step W23_145_6 (.step W23_145_7 (.step W23_145_8 (.step W23_145_9 (.step W23_145_10 (.step W23_145_11 (.step W23_145_12 (.step W23_145_13 (.step W23_145_14 (.step W23_145_15 (.step W23_145_16 (.step W23_145_17 (.step W23_145_18 (.step W23_145_19 (.step W23_145_20 (.step W23_145_21 (.step W23_145_22 (.step W23_145_23 (.nil _)))))))))))))))))))))))))
private def R23_146 : RowInfo := ⟨49308808782358125,4471724345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,35391983116089159,1445,39831845703788092,[2950961560779967,48881219332069342,42319040947446217,8718869520343717,10904782235346217,34120030796239342,7289296822665592,11550166877467,9764416852328092,4262192935358092]⟩,⟨3536379000,70179429997572918,904,34204483629853472,[19542189259558472,24226113668829722,5515305235727222,4358686988120972,26751139905062222,21678126753069722,36952929371323472,249031722512222,11765827014478472,20270269815260972]⟩,⟨707275800,92690406160548810,1,17471121134411404,[]⟩,⟨235758600,8608321554934421,0,1635171671599665,[]⟩,⟨1178793000,38999007918451458,1,8309210961639872,[]⟩,⟨196465500,12430384099675938,1,15286319502861672,[]⟩,⟨353637900,88553578922635221,0,4189769690512459,[]⟩,⟨353637900,44311448820234421,0,30260986228308980,[]⟩,⟨1768189500,94388142058608529,11,46297196745011122,[27040651699742835,34095255485354085,42337603608848460]⟩,⟨196465500,4660108422728459,0,15682706207392302,[]⟩,⟨117879300,51425991608429880,1,47237607030783389,[]⟩,⟨39293100,17282002359684631,0,47960794166265045,[]⟩,⟨1768189500,62401927958044689,5,37323365354975887,[49087305215129190,44715121698824190,45035857493282940]⟩,⟨1768189500,3225902752390579,2,125747728515617,[12708670312657969,30977368315927969,27322913403247969]⟩,⟨353637900,80822902664064090,0,2733411021950719,[]⟩,⟨117879300,38389401898619020,1,19259060261914560,[]⟩,⟨392931000,41329389693351169,1,9811408397580647,[]⟩,⟨130977000,68842250566408348,1,18776604926209437,[]⟩,⟨1746360,17526094917045750,1,26276145640967024,[]⟩,⟨83160,41826217609811249,0,1699917237805500,[]⟩,⟨3960,85754450056275000,0,47276602067165624,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_146_0 : Correct (atWord R23_146 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W23_146_1 : Correct (atWord R23_146 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W23_146_2 : Correct (atWord R23_146 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_146_3 : Correct (atWord R23_146 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_4 : Correct (atWord R23_146 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_5 : Correct (atWord R23_146 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_6 : Correct (atWord R23_146 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_7 : Correct (atWord R23_146 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_8 : Correct (atWord R23_146 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_146_9 : Correct (atWord R23_146 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_146_10 : Correct (atWord R23_146 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_11 : Correct (atWord R23_146 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_12 : Correct (atWord R23_146 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_146_13 : Correct (atWord R23_146 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_146_14 : Correct (atWord R23_146 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_146_15 : Correct (atWord R23_146 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_16 : Correct (atWord R23_146 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_17 : Correct (atWord R23_146 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_18 : Correct (atWord R23_146 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_19 : Correct (atWord R23_146 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_20 : Correct (atWord R23_146 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_21 : Correct (atWord R23_146 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_22 : Correct (atWord R23_146 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_146_23 : Correct (atWord R23_146 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_146 : wt ((2^4471724345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 4471724345 (R23_146.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_146_0 (.step W23_146_1 (.step W23_146_2 (.step W23_146_3 (.step W23_146_4 (.step W23_146_5 (.step W23_146_6 (.step W23_146_7 (.step W23_146_8 (.step W23_146_9 (.step W23_146_10 (.step W23_146_11 (.step W23_146_12 (.step W23_146_13 (.step W23_146_14 (.step W23_146_15 (.step W23_146_16 (.step W23_146_17 (.step W23_146_18 (.step W23_146_19 (.step W23_146_20 (.step W23_146_21 (.step W23_146_22 (.step W23_146_23 (.nil _)))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G1922 (r : ℕ) (hr : r ∈ ([1471160345, 1501778345, 2665262345, 3828746345, 4869758345, 5543354345, 6308804345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_48
  · exact c22_49
  · exact c22_87
  · exact c22_125
  · exact c22_159
  · exact c22_181
  · exact c22_206

set_option maxRecDepth 8192 in
theorem finite_G1923 (r : ℕ) (hr : r ∈ ([3736892345, 4441106345, 4471724345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact c23_122
  · exact c23_145
  · exact c23_146

end PascalCertified19
