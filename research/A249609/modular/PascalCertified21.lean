import PascalCertCommon

namespace PascalCertified21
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
private def R22_13 : RowInfo := ⟨2143861251406875,399530345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3169098852519202,0,137929806527467,[1060286469556875]⟩,⟨3536379000,4251656482160362,2,1572884009143393,[1196927928898976]⟩,⟨130977000,2374505086820569,0,881761271668550,[]⟩,⟨1178793000,1079180395461916,0,1869099370579662,[1513434083380284]⟩,⟨196465500,1673413699751154,1,1744725643706186,[]⟩,⟨196465500,3899571752322576,0,983269273762161,[]⟩,⟨1768189500,3095119331049437,0,225289681331251,[1622482047276288]⟩,⟨1768189500,13772135628263,1,460820747818399,[482321928829718]⟩,⟨589396500,3349646634004087,1,45205735768400,[751334412811631]⟩,⟨589396500,3252225079110850,2,565790262512124,[385547737713918]⟩,⟨196465500,1619403420746125,0,1151084093395742,[]⟩,⟨196465500,1975931522069358,0,653223643005141,[]⟩,⟨353637900,1797702511636859,1,1800787286528989,[1967972471887114]⟩,⟨1768189500,3146407603607705,1,633841567094647,[2141922791657804]⟩,⟨589396500,363375299753623,0,1865793215585453,[1450575967113227]⟩,⟨196465500,2337054600657455,0,1837567784607048,[]⟩,⟨130977000,363660619918950,0,1903573263580703,[]⟩,⟨1746360,1222950973182748,1,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_13_0 : Correct (atWord R22_13 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_13_1 : Correct (atWord R22_13 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_2 : Correct (atWord R22_13 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_13_3 : Correct (atWord R22_13 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_13_4 : Correct (atWord R22_13 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_13_5 : Correct (atWord R22_13 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_6 : Correct (atWord R22_13 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_13_7 : Correct (atWord R22_13 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_8 : Correct (atWord R22_13 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_9 : Correct (atWord R22_13 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_10 : Correct (atWord R22_13 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_13_11 : Correct (atWord R22_13 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_12 : Correct (atWord R22_13 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_13_13 : Correct (atWord R22_13 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_14 : Correct (atWord R22_13 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_13_15 : Correct (atWord R22_13 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_13_16 : Correct (atWord R22_13 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_17 : Correct (atWord R22_13 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_18 : Correct (atWord R22_13 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_19 : Correct (atWord R22_13 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_20 : Correct (atWord R22_13 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_21 : Correct (atWord R22_13 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_13_22 : Correct (atWord R22_13 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_13 : wt ((2^399530345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 399530345 (R22_13.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_13_0 (.step W22_13_1 (.step W22_13_2 (.step W22_13_3 (.step W22_13_4 (.step W22_13_5 (.step W22_13_6 (.step W22_13_7 (.step W22_13_8 (.step W22_13_9 (.step W22_13_10 (.step W22_13_11 (.step W22_13_12 (.step W22_13_13 (.step W22_13_14 (.step W22_13_15 (.step W22_13_16 (.step W22_13_17 (.step W22_13_18 (.step W22_13_19 (.step W22_13_20 (.step W22_13_21 (.step W22_13_22 (.nil _))))))))))))))))))))))))
private def R22_74 : RowInfo := ⟨2143861251406875,2267228345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3150537283242953,988,128649021889342,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875]⟩,⟨3536379000,3063716048480362,28,978913792303393,[268849465086476,1065078593595851,142256031842726,272718779910851,2122938239563976,1503314394882101,1987484762215226,511833578147726,351028936808351]⟩,⟨130977000,3952238475301818,1,1670627965909175,[]⟩,⟨1178793000,2174312982760667,1,272804412822162,[]⟩,⟨196465500,4030732997834904,0,779524041341186,[]⟩,⟨196465500,2377523071670077,0,222244933435911,[]⟩,⟨1768189500,2761011084076937,41,58235557845001,[153934177970626,69157753098751,779239679182501,180192929865001,735603415481251]⟩,⟨1768189500,2204037310225762,25,1555953335117149,[1286537852214649,644022116422774,601546913398399,1559238733792774,1481557196679649]⟩,⟨589396500,3999301558672837,1,370033198102775,[]⟩,⟨589396500,1600245413524600,0,1883661681125874,[]⟩,⟨196465500,1656526559298625,1,1169645662671992,[]⟩,⟨196465500,2328601338318109,0,829558551129516,[]⟩,⟨353637900,3709544147090608,1,612846852848989,[]⟩,⟨1768189500,195118088683954,4,1302058061039647,[231321762787147,1683976105617772,1949587892112772,1357460557818397,448446248806522]⟩,⟨589396500,474744715411123,1,1921477923414203,[]⟩,⟨196465500,165350995336205,1,751715981946423,[]⟩,⟨130977000,307975912090201,1,1875730909666328,[]⟩,⟨1746360,443365063580248,1,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_74_0 : Correct (atWord R22_74 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_74_1 : Correct (atWord R22_74 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_74_2 : Correct (atWord R22_74 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_74_3 : Correct (atWord R22_74 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_4 : Correct (atWord R22_74 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_5 : Correct (atWord R22_74 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_6 : Correct (atWord R22_74 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_74_7 : Correct (atWord R22_74 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_74_8 : Correct (atWord R22_74 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_74_9 : Correct (atWord R22_74 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_10 : Correct (atWord R22_74 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_11 : Correct (atWord R22_74 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_12 : Correct (atWord R22_74 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_13 : Correct (atWord R22_74 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_74_14 : Correct (atWord R22_74 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_74_15 : Correct (atWord R22_74 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_16 : Correct (atWord R22_74 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_17 : Correct (atWord R22_74 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_18 : Correct (atWord R22_74 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_19 : Correct (atWord R22_74 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_20 : Correct (atWord R22_74 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_21 : Correct (atWord R22_74 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_74_22 : Correct (atWord R22_74 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_74 : wt ((2^2267228345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2267228345 (R22_74.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_74_0 (.step W22_74_1 (.step W22_74_2 (.step W22_74_3 (.step W22_74_4 (.step W22_74_5 (.step W22_74_6 (.step W22_74_7 (.step W22_74_8 (.step W22_74_9 (.step W22_74_10 (.step W22_74_11 (.step W22_74_12 (.step W22_74_13 (.step W22_74_14 (.step W22_74_15 (.step W22_74_16 (.step W22_74_17 (.step W22_74_18 (.step W22_74_19 (.step W22_74_20 (.step W22_74_21 (.step W22_74_22 (.nil _))))))))))))))))))))))))
private def R22_111 : RowInfo := ⟨2143861251406875,3400094345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,960272108645452,2524,1177377685997467,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125,1192772812295625]⟩,⟨3536379000,93864964280363,1494,1637849501610268,[92514556962101,582477792413351,1190984695950851,96383871786476,1640337438381476,408181807583351,1811149854090851,29232776965226,1399757600916476,694166928282101,509120855635226,1603944147855851,928680928002101]⟩,⟨130977000,1464988192284318,1,427002824400425,[]⟩,⟨1178793000,2768283199600666,28,569789521242162,[1058675636112159,618778417547784,1385408595254034,1061295126735909]⟩,⟨196465500,3492447488823654,0,510381286835561,[]⟩,⟨196465500,2860123872852577,0,463545334027161,[]⟩,⟨1768189500,1925740466645687,0,1784461500536251,[]⟩,⟨1768189500,3391977743905762,1,6062300550274,[]⟩,⟨589396500,3479577618937837,1,110171228235275,[]⟩,⟨589396500,3901880003779600,1,890617724846499,[]⟩,⟨196465500,1749334405679875,1,1216049585862617,[]⟩,⟨196465500,1066414627533108,1,198465195737016,[]⟩,⟨353637900,2057564481504358,0,1930718271462739,[]⟩,⟨1768189500,3536200558408954,0,828738044495272,[]⟩,⟨589396500,753168254554872,0,2060689692986078,[]⟩,⟨196465500,1167675736253704,1,1252878352405173,[]⟩,⟨130977000,2312625393925200,0,734194399176953,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_111_0 : Correct (atWord R22_111 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_111_1 : Correct (atWord R22_111 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_111_2 : Correct (atWord R22_111 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_111_3 : Correct (atWord R22_111 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_111_4 : Correct (atWord R22_111 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_111_5 : Correct (atWord R22_111 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_6 : Correct (atWord R22_111 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_7 : Correct (atWord R22_111 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_8 : Correct (atWord R22_111 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_9 : Correct (atWord R22_111 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_10 : Correct (atWord R22_111 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_11 : Correct (atWord R22_111 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_12 : Correct (atWord R22_111 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_13 : Correct (atWord R22_111 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_14 : Correct (atWord R22_111 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_15 : Correct (atWord R22_111 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_16 : Correct (atWord R22_111 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_17 : Correct (atWord R22_111 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_18 : Correct (atWord R22_111 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_19 : Correct (atWord R22_111 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_20 : Correct (atWord R22_111 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_21 : Correct (atWord R22_111 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_111_22 : Correct (atWord R22_111 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_111 : wt ((2^3400094345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3400094345 (R22_111.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_111_0 (.step W22_111_1 (.step W22_111_2 (.step W22_111_3 (.step W22_111_4 (.step W22_111_5 (.step W22_111_6 (.step W22_111_7 (.step W22_111_8 (.step W22_111_9 (.step W22_111_10 (.step W22_111_11 (.step W22_111_12 (.step W22_111_13 (.step W22_111_14 (.step W22_111_15 (.step W22_111_16 (.step W22_111_17 (.step W22_111_18 (.step W22_111_19 (.step W22_111_20 (.step W22_111_21 (.step W22_111_22 (.nil _))))))))))))))))))))))))
private def R22_113 : RowInfo := ⟨2143861251406875,3461330345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2927798451927952,2524,17279606231842,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125,1192772812295625]⟩,⟨3536379000,1671598352761612,16168,282854944444018,[1995075407777726,34911498763976,30886616185226,1998944722602101,1092771144732101,1391944979224601,1569849453499601,1625527734722726,239659521150851,452866527690851,2105415813392726,443846068090226,687380527410851]⟩,⟨130977000,1446426623008068,0,417722039762300,[]⟩,⟨1178793000,2452736521904416,5,412016182394037,[130597172299659,2140827098200284,1376127810615909,133216662923409]⟩,⟨196465500,2304507055143654,1,2060272321402436,[]⟩,⟨196465500,1263828915095076,0,1809259106555286,[]⟩,⟨1768189500,3039434623220686,1,197447327416876,[]⟩,⟨1768189500,2760884388513262,1,1834376874260899,[]⟩,⟨589396500,3219715649070336,0,2124101494708400,[]⟩,⟨589396500,3215101940558351,1,547228693235874,[]⟩,⟨196465500,2102004221928624,1,1392384493986992,[]⟩,⟨196465500,2272916630489358,1,801716197215141,[]⟩,⟨353637900,925308755653108,1,1364590408537114,[]⟩,⟨1768189500,3369146434922704,1,745210982752147,[]⟩,⟨589396500,1811177703301123,1,445833165952328,[]⟩,⟨196465500,4118965251177455,0,584661858460173,[]⟩,⟨130977000,3927481920958950,0,1541622662693828,[]⟩,⟨1746360,3951501656791498,0,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_113_0 : Correct (atWord R22_113 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_113_1 : Correct (atWord R22_113 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_113_2 : Correct (atWord R22_113 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_113_3 : Correct (atWord R22_113 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_113_4 : Correct (atWord R22_113 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_113_5 : Correct (atWord R22_113 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_6 : Correct (atWord R22_113 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_7 : Correct (atWord R22_113 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_8 : Correct (atWord R22_113 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_9 : Correct (atWord R22_113 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_10 : Correct (atWord R22_113 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_11 : Correct (atWord R22_113 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_12 : Correct (atWord R22_113 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_13 : Correct (atWord R22_113 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_14 : Correct (atWord R22_113 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_15 : Correct (atWord R22_113 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_16 : Correct (atWord R22_113 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_17 : Correct (atWord R22_113 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_18 : Correct (atWord R22_113 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_19 : Correct (atWord R22_113 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_20 : Correct (atWord R22_113 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_21 : Correct (atWord R22_113 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_113_22 : Correct (atWord R22_113 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_113 : wt ((2^3461330345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3461330345 (R22_113.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_113_0 (.step W22_113_1 (.step W22_113_2 (.step W22_113_3 (.step W22_113_4 (.step W22_113_5 (.step W22_113_6 (.step W22_113_7 (.step W22_113_8 (.step W22_113_9 (.step W22_113_10 (.step W22_113_11 (.step W22_113_12 (.step W22_113_13 (.step W22_113_14 (.step W22_113_15 (.step W22_113_16 (.step W22_113_17 (.step W22_113_18 (.step W22_113_19 (.step W22_113_20 (.step W22_113_21 (.step W22_113_22 (.nil _))))))))))))))))))))))))
private def R22_118 : RowInfo := ⟨2143861251406875,3614420345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3558891807320452,11974,332826283928092,[2041444666243717,806754906581842,676160276179342,1377768871586842,1419820335182467,1052595130599967,2092057425315592,1245894523748092,279454952164342,1208814789414967,1684964839181842,1386563146856842,1093392753936217]⟩,⟨3536379000,3472070572557862,1798,1183091054342143,[527927329515268,1631150791700893,1485873003812143,757615095322768,492726445892143,203926301525893,1901258129606518,178307931482143,1152738905640268,89040606240268,792371917642768,1678603419189643,553154117351518]⟩,⟨130977000,3543883951224318,1,1466450703870425,[]⟩,⟨1178793000,3807731079070666,17,1089513460977162,[1269305852774037,1957635752442162,1417589872765287,1035520478451537]⟩,⟨196465500,3622378473757405,1,575346779302436,[]⟩,⟨196465500,1560814023515076,1,1957751660765286,[]⟩,⟨1768189500,1535947511844436,0,1589565023135626,[]⟩,⟨1768189500,1183151000032012,0,1045510180020274,[]⟩,⟨589396500,2570060724401586,1,1799274032374025,[]⟩,⟨589396500,3642018033912100,0,760686739912749,[]⟩,⟨196465500,839817511143624,0,761291138594492,[]⟩,⟨196465500,3145310386473108,0,1237913075207016,[]⟩,⟨353637900,238530692431858,1,1021201376926489,[]⟩,⟨1768189500,807649874800204,1,1608323954097772,[]⟩,⟨589396500,2312340073759872,0,696414351181703,[]⟩,⟨196465500,777882781452455,0,1057981875004548,[]⟩,⟨130977000,1533039484322700,1,344401444375703,[]⟩,⟨1746360,443365063580248,0,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_118_0 : Correct (atWord R22_118 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_118_1 : Correct (atWord R22_118 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_118_2 : Correct (atWord R22_118 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_118_3 : Correct (atWord R22_118 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_118_4 : Correct (atWord R22_118 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_118_5 : Correct (atWord R22_118 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_6 : Correct (atWord R22_118 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_7 : Correct (atWord R22_118 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_8 : Correct (atWord R22_118 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_9 : Correct (atWord R22_118 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_10 : Correct (atWord R22_118 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_11 : Correct (atWord R22_118 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_12 : Correct (atWord R22_118 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_13 : Correct (atWord R22_118 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_14 : Correct (atWord R22_118 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_15 : Correct (atWord R22_118 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_16 : Correct (atWord R22_118 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_17 : Correct (atWord R22_118 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_18 : Correct (atWord R22_118 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_19 : Correct (atWord R22_118 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_20 : Correct (atWord R22_118 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_21 : Correct (atWord R22_118 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_118_22 : Correct (atWord R22_118 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_118 : wt ((2^3614420345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3614420345 (R22_118.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_118_0 (.step W22_118_1 (.step W22_118_2 (.step W22_118_3 (.step W22_118_4 (.step W22_118_5 (.step W22_118_6 (.step W22_118_7 (.step W22_118_8 (.step W22_118_9 (.step W22_118_10 (.step W22_118_11 (.step W22_118_12 (.step W22_118_13 (.step W22_118_14 (.step W22_118_15 (.step W22_118_16 (.step W22_118_17 (.step W22_118_18 (.step W22_118_19 (.step W22_118_20 (.step W22_118_21 (.step W22_118_22 (.nil _))))))))))))))))))))))))
private def R22_151 : RowInfo := ⟨2143861251406875,4624814345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1721296448971703,170,1557889856160592,[203849307894967,1419286692698092,1901223848411842,1684034764644967,2032352121298717,133797451425592,254462066966842,1858426309864342,1504518524396842]⟩,⟨3536379000,1634475214209112,12,264293375167768,[834193222573393,99821326410268,567075324637768,1063880988380893,1105258232008393,1428989873758393,63662771257768,790839717598393,233941226465893]⟩,⟨130977000,1093756806759319,0,241387131637925,[]⟩,⟨1178793000,745072148489417,0,1702045247093412,[]⟩,⟨196465500,1172251329292405,0,1494144458476811,[]⟩,⟨196465500,948282237398826,1,1651485767707161,[]⟩,⟨1768189500,2761011084076937,3,58235557845001,[1984432648163163,340006357753788,1671164386765038,1385600685058788]⟩,⟨1768189500,3633278144497012,22,126712500845899,[927799591459718,396965760947843,1292782853860343,374715865264718]⟩,⟨589396500,2570060724401586,1,1799274032374025,[]⟩,⟨589396500,3029486247795850,0,454420846854624,[]⟩,⟨196465500,227285725027375,0,455025245536367,[]⟩,⟨196465500,3757842172589359,0,1544178968265141,[]⟩,⟨353637900,851062478548109,2,1327467269984614,[1800918348400864]⟩,⟨1768189500,195118088683954,18,1302058061039647,[1974868668171554,504583030107179,1492056856305929,1674255078019679]⟩,⟨589396500,474744715411123,1,1921477923414203,[]⟩,⟨196465500,165350995336205,1,751715981946423,[]⟩,⟨130977000,307975912090201,1,1875730909666328,[]⟩,⟨1746360,443365063580248,1,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_151_0 : Correct (atWord R22_151 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_151_1 : Correct (atWord R22_151 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_151_2 : Correct (atWord R22_151 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_151_3 : Correct (atWord R22_151 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_4 : Correct (atWord R22_151 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_5 : Correct (atWord R22_151 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_6 : Correct (atWord R22_151 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_151_7 : Correct (atWord R22_151 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_151_8 : Correct (atWord R22_151 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_151_9 : Correct (atWord R22_151 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_10 : Correct (atWord R22_151 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_11 : Correct (atWord R22_151 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_12 : Correct (atWord R22_151 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_151_13 : Correct (atWord R22_151 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_151_14 : Correct (atWord R22_151 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_151_15 : Correct (atWord R22_151 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_16 : Correct (atWord R22_151 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_17 : Correct (atWord R22_151 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_18 : Correct (atWord R22_151 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_19 : Correct (atWord R22_151 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_20 : Correct (atWord R22_151 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_21 : Correct (atWord R22_151 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_151_22 : Correct (atWord R22_151 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_151 : wt ((2^4624814345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4624814345 (R22_151.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_151_0 (.step W22_151_1 (.step W22_151_2 (.step W22_151_3 (.step W22_151_4 (.step W22_151_5 (.step W22_151_6 (.step W22_151_7 (.step W22_151_8 (.step W22_151_9 (.step W22_151_10 (.step W22_151_11 (.step W22_151_12 (.step W22_151_13 (.step W22_151_14 (.step W22_151_15 (.step W22_151_16 (.step W22_151_17 (.step W22_151_18 (.step W22_151_19 (.step W22_151_20 (.step W22_151_21 (.step W22_151_22 (.nil _))))))))))))))))))))))))
private def R22_155 : RowInfo := ⟨2143861251406875,4747286345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1368626632722953,964,1381554948036217,[1865109758119342,324154105399342,1724888940287467,1201433963462467,937219533999967,2101323794708092,1915722517191217,763293722565592,1328183616272467]⟩,⟨3536379000,502219488357862,127,1842026763649018,[2105660717996518,758757035717143,947461712143,191487232397143,1764193941315268,862862010832768,1335130266680893,1449775426905268,1811674614947143]⟩,⟨130977000,1056633668206819,0,222825562361675,[]⟩,⟨1178793000,113978793096917,0,1386498569397162,[]⟩,⟨196465500,3084092964746155,0,306204024796811,[]⟩,⟨196465500,2043414824697576,0,55190809949661,[]⟩,⟨1768189500,700676894413187,31,1171929714420001,[1000669476521913,581306758345038,74869429007538,401837513417538]⟩,⟨1768189500,2371091433712012,10,1639480396860274,[816430175802218,2123191703639093,262615759028468,263346449607218]⟩,⟨589396500,2050336784666586,1,1539412062506525,[]⟩,⟨589396500,1655930121353350,0,1911504035040249,[]⟩,⟨196465500,932625357524874,1,807695061785117,[]⟩,⟨196465500,1883123675688109,1,606819719814516,[]⟩,⟨353637900,2874273529659359,1,195211544133364,[]⟩,⟨1768189500,4148732344525205,3,1135003937553397,[230081156204054,1822454448720929,359801130454679,2073328817459054]⟩,⟨589396500,2590763612903623,1,835626120753578,[]⟩,⟨196465500,1780207522369954,1,1559144245463298,[]⟩,⟨130977000,3537688966157700,1,1346726185293203,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_155_0 : Correct (atWord R22_155 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_155_1 : Correct (atWord R22_155 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_155_2 : Correct (atWord R22_155 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_155_3 : Correct (atWord R22_155 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_4 : Correct (atWord R22_155 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_5 : Correct (atWord R22_155 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_6 : Correct (atWord R22_155 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_155_7 : Correct (atWord R22_155 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_155_8 : Correct (atWord R22_155 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_155_9 : Correct (atWord R22_155 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_10 : Correct (atWord R22_155 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_11 : Correct (atWord R22_155 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_12 : Correct (atWord R22_155 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_13 : Correct (atWord R22_155 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_155_14 : Correct (atWord R22_155 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_155_15 : Correct (atWord R22_155 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_16 : Correct (atWord R22_155 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_17 : Correct (atWord R22_155 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_18 : Correct (atWord R22_155 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_19 : Correct (atWord R22_155 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_20 : Correct (atWord R22_155 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_21 : Correct (atWord R22_155 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_155_22 : Correct (atWord R22_155 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_155 : wt ((2^4747286345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4747286345 (R22_155.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_155_0 (.step W22_155_1 (.step W22_155_2 (.step W22_155_3 (.step W22_155_4 (.step W22_155_5 (.step W22_155_6 (.step W22_155_7 (.step W22_155_8 (.step W22_155_9 (.step W22_155_10 (.step W22_155_11 (.step W22_155_12 (.step W22_155_13 (.step W22_155_14 (.step W22_155_15 (.step W22_155_16 (.step W22_155_17 (.step W22_155_18 (.step W22_155_19 (.step W22_155_20 (.step W22_155_21 (.step W22_155_22 (.nil _))))))))))))))))))))))))
private def R23_91 : RowInfo := ⟨49308808782358125,2787734345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,54176291223654158,565,49223999757570592,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875,46622351722196250,40928944100859375,19787139622222500]⟩,⟨3536379000,70179429997572919,3969,34204483629853472,[41351192523422704,44344152243887704,28016206750206454,18766484708378329,44902781353050829,45635792227450204,56899470910204,27730956858225829,1355372425707079,18099155066023954,23022436150084579]⟩,⟨707275800,55121789945418810,0,47995621809204529,[]⟩,⟨235758600,3912244528043171,1,48595941940512165,[]⟩,⟨1178793000,43695084945342709,0,10657249475085497,[48129877042972835]⟩,⟨196465500,92263693556827189,1,5894165449079172,[]⟩,⟨353637900,69769270815070221,1,44106424419088084,[]⟩,⟨353637900,53703602874016921,0,34957063255200230,[]⟩,⟨1768189500,75603833951043528,6,36905042691228622,[3760371526252372,14746854743652997]⟩,⟨196465500,65709109772314709,0,46207206882185427,[]⟩,⟨117879300,18553452420191130,1,30801337436664014,[]⟩,⟨39293100,92419234789944631,0,36220601599036920,[]⟩,⟨1768189500,62401927958044689,5,37323365354975887,[34443874588460887,9093927615808387]⟩,⟨1768189500,92451366263324329,1,44738479483982492,[27739033385526242,34854753003765617]⟩,⟨353637900,38558209422042840,0,30909873183298219,[]⟩,⟨117879300,80654095140640271,1,40391406882925185,[]⟩,⟨392931000,69505851854698669,3,23899639478254397,[736749137121272]⟩,⟨130977000,12489326243713348,1,39908951547220062,[]⟩,⟨1746360,17526094917045750,1,26276145640967024,[]⟩,⟨83160,41826217609811249,0,1699917237805500,[]⟩,⟨3960,85754450056275000,0,47276602067165624,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_91_0 : Correct (atWord R23_91 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W23_91_1 : Correct (atWord R23_91 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W23_91_2 : Correct (atWord R23_91 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_91_3 : Correct (atWord R23_91 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_4 : Correct (atWord R23_91 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_91_5 : Correct (atWord R23_91 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_91_6 : Correct (atWord R23_91 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_7 : Correct (atWord R23_91 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_8 : Correct (atWord R23_91 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_91_9 : Correct (atWord R23_91 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_91_10 : Correct (atWord R23_91 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_11 : Correct (atWord R23_91 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_12 : Correct (atWord R23_91 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_91_13 : Correct (atWord R23_91 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_91_14 : Correct (atWord R23_91 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_91_15 : Correct (atWord R23_91 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_16 : Correct (atWord R23_91 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_91_17 : Correct (atWord R23_91 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_91_18 : Correct (atWord R23_91 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_19 : Correct (atWord R23_91 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_20 : Correct (atWord R23_91 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_21 : Correct (atWord R23_91 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_22 : Correct (atWord R23_91 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_91_23 : Correct (atWord R23_91 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_91 : wt ((2^2787734345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 2787734345 (R23_91.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_91_0 (.step W23_91_1 (.step W23_91_2 (.step W23_91_3 (.step W23_91_4 (.step W23_91_5 (.step W23_91_6 (.step W23_91_7 (.step W23_91_8 (.step W23_91_9 (.step W23_91_10 (.step W23_91_11 (.step W23_91_12 (.step W23_91_13 (.step W23_91_14 (.step W23_91_15 (.step W23_91_16 (.step W23_91_17 (.step W23_91_18 (.step W23_91_19 (.step W23_91_20 (.step W23_91_21 (.step W23_91_22 (.step W23_91_23 (.nil _)))))))))))))))))))))))))
private def R23_92 : RowInfo := ⟨49308808782358125,2818352345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3707384361530409,565,19701823823694967,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875,46622351722196250,40928944100859375,19787139622222500]⟩,⟨3536379000,21455310647416669,469,26993313966030347,[36942819820313329,10840519700256454,19932643330399579,16501973256675829,17830732563640204,7538171287947079,6367833024835204,26385243085697704,40436756536851454,9403059860100829,25964444880370204]⟩,⟨707275800,48476748144521311,1,3939737132025154,[]⟩,⟨235758600,53267457233591920,0,26108600762335290,[]⟩,⟨1178793000,46572128183161458,0,46397551116504872,[48306211951097210]⟩,⟨196465500,40217053306222188,0,1309457837845422,[]⟩,⟨353637900,79309917423062721,0,36013580214643084,[]⟩,⟨353637900,88302368004946920,1,13666943295341480,[]⟩,⟨1768189500,43826427350103529,0,12440894385131122,[24929841285815497,17846636812786747]⟩,⟨196465500,74655786163467209,1,39961238820727302,[]⟩,⟨117879300,15565039766714881,0,29307131109925889,[]⟩,⟨39293100,35546586527514631,1,3496554965008170,[]⟩,⟨1768189500,76434474330889688,1,12181719770295262,[30740841517849012,20397923305044637]⟩,⟨1768189500,51226120900773078,1,32701301808334367,[5288815345901867,2297760493223117]⟩,⟨353637900,47356393258985340,0,37452826353176344,[]⟩,⟨117879300,25470549682349021,1,47101414176289560,[]⟩,⟨392931000,61431569219529918,3,41301110674738772,[34370312665686272]⟩,⟨130977000,53194847666529598,0,47398544750186937,[]⟩,⟨1746360,39744293340717000,1,48104551109837024,[]⟩,⟨83160,97566610146389999,1,20994668500467375,[]⟩,⟨3960,81466727553461251,1,34413434558724374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_92_0 : Correct (atWord R23_92 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W23_92_1 : Correct (atWord R23_92 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W23_92_2 : Correct (atWord R23_92 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_92_3 : Correct (atWord R23_92 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_4 : Correct (atWord R23_92 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_92_5 : Correct (atWord R23_92 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_92_6 : Correct (atWord R23_92 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_7 : Correct (atWord R23_92 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_8 : Correct (atWord R23_92 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_92_9 : Correct (atWord R23_92 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_92_10 : Correct (atWord R23_92 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_11 : Correct (atWord R23_92 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_12 : Correct (atWord R23_92 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_92_13 : Correct (atWord R23_92 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_92_14 : Correct (atWord R23_92 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_92_15 : Correct (atWord R23_92 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_16 : Correct (atWord R23_92 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_92_17 : Correct (atWord R23_92 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_92_18 : Correct (atWord R23_92 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_19 : Correct (atWord R23_92 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_20 : Correct (atWord R23_92 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_21 : Correct (atWord R23_92 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_22 : Correct (atWord R23_92 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_92_23 : Correct (atWord R23_92 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_92 : wt ((2^2818352345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 2818352345 (R23_92.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_92_0 (.step W23_92_1 (.step W23_92_2 (.step W23_92_3 (.step W23_92_4 (.step W23_92_5 (.step W23_92_6 (.step W23_92_7 (.step W23_92_8 (.step W23_92_9 (.step W23_92_10 (.step W23_92_11 (.step W23_92_12 (.step W23_92_13 (.step W23_92_14 (.step W23_92_15 (.step W23_92_16 (.step W23_92_17 (.step W23_92_18 (.step W23_92_19 (.step W23_92_20 (.step W23_92_21 (.step W23_92_22 (.step W23_92_23 (.nil _)))))))))))))))))))))))))
private def R23_136 : RowInfo := ⟨49308808782358125,4165544345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,8403461388421658,2110,22049862337140592,[25596076077804967,23748854532026842,28824780083612467,44227151545809967,24361919960627467,37776659943660592,44941440099538717,19900271646379342,32715797262411217,1180972435500592,22483203213219967]⟩,⟨3536379000,21455310647416669,512,26993313966030347,[33769632109804097,4151776496565347,30462054343007222,16442268586959722,245218978577222,27330124597687847,40461065964534722,46634393343860972,38856437373165347,38785435168320347,20438020379224097]⟩,⟨707275800,39084594090738811,0,48552468887492029,[]⟩,⟨235758600,76747842368048171,0,37848793329563415,[]⟩,⟨1178793000,23091743048705208,2,34657358549276747,[37530076203607997,14370766596444872]⟩,⟨196465500,35520976279330939,0,48270228106757922,[]⟩,⟨353637900,74613840396171471,1,33665541701197459,[]⟩,⟨353637900,41341597736034421,1,39495366943243355,[]⟩,⟨1768189500,39130350323212279,1,10092855871685497,[15755217579782835,7496526712487835]⟩,⟨196465500,65263632109684709,0,35265161793836052,[]⟩,⟨117879300,81310118143192381,0,12870861515806514,[]⟩,⟨39293100,54330894635079630,1,12888709018790670,[]⟩,⟨1768189500,76434474330889689,7,12181719770295262,[32084907758084190,33838042102941690]⟩,⟨1768189500,98186891169685578,1,6872878160432492,[6861775990639219,35849780250943594]⟩,⟨353637900,61444624339659090,0,44496941893513219,[]⟩,⟨117879300,11382318601675270,1,40057298635952685,[]⟩,⟨392931000,19166875977508668,1,20168764053728147,[]⟩,⟨130977000,39106616585855848,0,40354429209850062,[]⟩,⟨1746360,39744293340717000,1,48104551109837024,[]⟩,⟨83160,97566610146389999,1,20994668500467375,[]⟩,⟨3960,81466727553461251,1,34413434558724374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_136_0 : Correct (atWord R23_136 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W23_136_1 : Correct (atWord R23_136 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W23_136_2 : Correct (atWord R23_136 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_136_3 : Correct (atWord R23_136 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_4 : Correct (atWord R23_136 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_136_5 : Correct (atWord R23_136 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_136_6 : Correct (atWord R23_136 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_7 : Correct (atWord R23_136 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_8 : Correct (atWord R23_136 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_136_9 : Correct (atWord R23_136 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_136_10 : Correct (atWord R23_136 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_11 : Correct (atWord R23_136 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_12 : Correct (atWord R23_136 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_136_13 : Correct (atWord R23_136 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_136_14 : Correct (atWord R23_136 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_136_15 : Correct (atWord R23_136 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_16 : Correct (atWord R23_136 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_17 : Correct (atWord R23_136 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_18 : Correct (atWord R23_136 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_19 : Correct (atWord R23_136 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_20 : Correct (atWord R23_136 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_21 : Correct (atWord R23_136 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_22 : Correct (atWord R23_136 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_136_23 : Correct (atWord R23_136 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_136 : wt ((2^4165544345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 4165544345 (R23_136.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_136_0 (.step W23_136_1 (.step W23_136_2 (.step W23_136_3 (.step W23_136_4 (.step W23_136_5 (.step W23_136_6 (.step W23_136_7 (.step W23_136_8 (.step W23_136_9 (.step W23_136_10 (.step W23_136_11 (.step W23_136_12 (.step W23_136_13 (.step W23_136_14 (.step W23_136_15 (.step W23_136_16 (.step W23_136_17 (.step W23_136_18 (.step W23_136_19 (.step W23_136_20 (.step W23_136_21 (.step W23_136_22 (.step W23_136_23 (.nil _)))))))))))))))))))))))))
private def R23_139 : RowInfo := ⟨49308808782358125,4257398345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2779305897717909,1535,25669368346009342,[3795512962849342,45438048231324967,26012702338260592,3131837168192467,37475668654298092,9238247181426217,25284738235989967,48021049099898092,49198470779721217,17969911845868717,12014478141414967]⟩,⟨3536379000,29640962698242919,3534,24654556237222847,[35718596883810347,18963908779012847,34554880368420347,37685984623627847,23632796266652222,7840476857625347,40266169487134097,5706133089729722,23654512135916597,2144897417002847,18099262650416597]⟩,⟨707275800,23437191190860061,1,27865599929111404,[]⟩,⟨235758600,57592302874958170,1,11120133571763415,[]⟩,⟨1178793000,91750987801553958,3,26109755897563622,[31738866589417997]⟩,⟨196465500,29451343125997189,0,40947689027277297,[]⟩,⟨353637900,73221722700452721,0,17962454093489959,[]⟩,⟨353637900,25081663050039421,1,9926787086177105,[]⟩,⟨1768189500,59566638096363528,4,37461889769516122,[13138036311831585,7329472589001585]⟩,⟨196465500,44938713752190959,1,22958841363682302,[]⟩,⟨117879300,72344880182763630,1,8388242535592139,[]⟩,⟨39293100,29495514943457131,0,6902602927200045,[]⟩,⟨1768189500,75654888421287188,2,5360343061273387,[16604558981691690,44390294236489815]⟩,⟨1768189500,77416495149561829,7,32933321424287492,[23622873047092969,5445929776446094]⟩,⟨353637900,19235615805466590,0,6241547615161969,[]⟩,⟨117879300,4477414830910271,1,43036430504790810,[]⟩,⟨392931000,46396698105767418,2,29495952615043772,[47077999284241385]⟩,⟨130977000,32591505769892098,0,22089845042020062,[]⟩,⟨1746360,84960276097662000,1,49273929974240774,[]⟩,⟨83160,84703442637948749,0,31713974757501750,[]⟩,⟨3960,21438612514068750,1,2255515787621249,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_139_0 : Correct (atWord R23_139 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W23_139_1 : Correct (atWord R23_139 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W23_139_2 : Correct (atWord R23_139 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_139_3 : Correct (atWord R23_139 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_4 : Correct (atWord R23_139 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_139_5 : Correct (atWord R23_139 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_139_6 : Correct (atWord R23_139 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_7 : Correct (atWord R23_139 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_8 : Correct (atWord R23_139 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_139_9 : Correct (atWord R23_139 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_139_10 : Correct (atWord R23_139 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_11 : Correct (atWord R23_139 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_12 : Correct (atWord R23_139 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_139_13 : Correct (atWord R23_139 13) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_139_14 : Correct (atWord R23_139 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_139_15 : Correct (atWord R23_139 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_16 : Correct (atWord R23_139 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_139_17 : Correct (atWord R23_139 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_139_18 : Correct (atWord R23_139 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_19 : Correct (atWord R23_139 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_20 : Correct (atWord R23_139 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_21 : Correct (atWord R23_139 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_22 : Correct (atWord R23_139 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_139_23 : Correct (atWord R23_139 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_139 : wt ((2^4257398345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 4257398345 (R23_139.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_139_0 (.step W23_139_1 (.step W23_139_2 (.step W23_139_3 (.step W23_139_4 (.step W23_139_5 (.step W23_139_6 (.step W23_139_7 (.step W23_139_8 (.step W23_139_9 (.step W23_139_10 (.step W23_139_11 (.step W23_139_12 (.step W23_139_13 (.step W23_139_14 (.step W23_139_15 (.step W23_139_16 (.step W23_139_17 (.step W23_139_18 (.step W23_139_19 (.step W23_139_20 (.step W23_139_21 (.step W23_139_22 (.step W23_139_23 (.nil _)))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G2122 (r : ℕ) (hr : r ∈ ([399530345, 2267228345, 3400094345, 3461330345, 3614420345, 4624814345, 4747286345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_13
  · exact c22_74
  · exact c22_111
  · exact c22_113
  · exact c22_118
  · exact c22_151
  · exact c22_155

set_option maxRecDepth 8192 in
theorem finite_G2123 (r : ℕ) (hr : r ∈ ([2787734345, 2818352345, 4165544345, 4257398345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact c23_91
  · exact c23_92
  · exact c23_136
  · exact c23_139

end PascalCertified21
