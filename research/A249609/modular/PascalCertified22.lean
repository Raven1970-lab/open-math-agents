import PascalCertCommon

namespace PascalCertified22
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
private def R22_34 : RowInfo := ⟨2143861251406875,1042508345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2389512942916702,28,1891998103133092,[1060286469556875,306139762025625,574816136895000,722764633655625]⟩,⟨3536379000,1523105798551613,6,208608667339018,[807134974097726,1297098209548976,1905605113086476,811004288922101]⟩,⟨130977000,35747358013068,1,1856243658671675,[]⟩,⟨1178793000,4197524033871916,1,1284409938377787,[344055218976534,2048019251819034,670788178118409,346674709600284]⟩,⟨196465500,2063206654552405,0,1939622121106811,[]⟩,⟨196465500,1642204310076,0,1178165751162786,[]⟩,⟨1768189500,1925740466645686,24,1784461500536251,[1817378524676913,785484020383788,1197844370220663,1218546561572538]⟩,⟨1768189500,1962736909634513,23,1435303134821524,[2041493748034718,285596345290343,875147545144718,1488410021839718]⟩,⟨589396500,621095950395337,0,824791645370900,[]⟩,⟨589396500,2472639169508350,1,175997307710874,[]⟩,⟨196465500,3178575239951124,1,1930670002998242,[]⟩,⟨196465500,3924896296075608,1,1627706030008266,[]⟩,⟨353637900,628323647233109,2,1216097854327114,[1690131338279679]⟩,⟨1768189500,3536200558408954,22,828738044495272,[1557233359455929,1618277186682179,1380687440648429,1256619769304054]⟩,⟨589396500,753168254554872,0,2060689692986078,[]⟩,⟨196465500,1167675736253704,1,1252878352405173,[]⟩,⟨130977000,2312625393925200,0,734194399176953,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_34_0 : Correct (atWord R22_34 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_34_1 : Correct (atWord R22_34 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_34_2 : Correct (atWord R22_34 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_34_3 : Correct (atWord R22_34 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_34_4 : Correct (atWord R22_34 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_34_5 : Correct (atWord R22_34 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_6 : Correct (atWord R22_34 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_34_7 : Correct (atWord R22_34 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_34_8 : Correct (atWord R22_34 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_34_9 : Correct (atWord R22_34 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_10 : Correct (atWord R22_34 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_11 : Correct (atWord R22_34 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_12 : Correct (atWord R22_34 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_34_13 : Correct (atWord R22_34 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_34_14 : Correct (atWord R22_34 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_34_15 : Correct (atWord R22_34 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_16 : Correct (atWord R22_34 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_17 : Correct (atWord R22_34 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_18 : Correct (atWord R22_34 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_19 : Correct (atWord R22_34 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_20 : Correct (atWord R22_34 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_21 : Correct (atWord R22_34 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_34_22 : Correct (atWord R22_34 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_34 : wt ((2^1042508345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1042508345 (R22_34.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_34_0 (.step W22_34_1 (.step W22_34_2 (.step W22_34_3 (.step W22_34_4 (.step W22_34_5 (.step W22_34_6 (.step W22_34_7 (.step W22_34_8 (.step W22_34_9 (.step W22_34_10 (.step W22_34_11 (.step W22_34_12 (.step W22_34_13 (.step W22_34_14 (.step W22_34_15 (.step W22_34_16 (.step W22_34_17 (.step W22_34_18 (.step W22_34_19 (.step W22_34_20 (.step W22_34_21 (.step W22_34_22 (.nil _))))))))))))))))))))))))
private def R22_76 : RowInfo := ⟨2143861251406875,2328464345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,830341123711703,988,1112412193530592,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875]⟩,⟨3536379000,353726934147863,848,1767780486544018,[27549064495226,517512299946476,1126019203483976,31418379319601,1575371945914601,343216315116476,1746184361623976,2108128535905226,1334792108449601]⟩,⟨130977000,3933676906025568,1,1661347181271050,[]⟩,⟨1178793000,1858766305064417,1,115031073974037,[]⟩,⟨196465500,2842792564154904,0,185553824501186,[]⟩,⟨196465500,781228113912576,0,1567958705964036,[]⟩,⟨1768189500,3874705240651936,30,615082636132501,[98249470141876,932270724444376,1336086757470001,124508222036251]⟩,⟨1768189500,1572943954833262,25,1240406657420899,[1889788853692774,941007224842774,286000235702149,18628483864024]⟩,⟨589396500,3739439588805336,0,240102213169025,[]⟩,⟨589396500,913467350303350,0,1540272649515249,[]⟩,⟨196465500,2009196375547374,0,1345980570796367,[]⟩,⟨196465500,3535103341274358,1,1432809552607641,[]⟩,⟨353637900,2577288421239358,0,46718989923364,[]⟩,⟨1768189500,28063965197705,1,1218530999296522,[454060594102147,375385471642147,1866060830369647,1580199389133397]⟩,⟨589396500,1532754164157373,0,306621396380453,[]⟩,⟨196465500,3116640510259954,1,83499488001423,[]⟩,⟨130977000,1922832439123950,0,539297921776328,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_76_0 : Correct (atWord R22_76 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_76_1 : Correct (atWord R22_76 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_76_2 : Correct (atWord R22_76 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_76_3 : Correct (atWord R22_76 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_4 : Correct (atWord R22_76 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_5 : Correct (atWord R22_76 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_6 : Correct (atWord R22_76 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_76_7 : Correct (atWord R22_76 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_76_8 : Correct (atWord R22_76 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_76_9 : Correct (atWord R22_76 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_10 : Correct (atWord R22_76 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_11 : Correct (atWord R22_76 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_12 : Correct (atWord R22_76 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_13 : Correct (atWord R22_76 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_76_14 : Correct (atWord R22_76 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_76_15 : Correct (atWord R22_76 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_16 : Correct (atWord R22_76 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_17 : Correct (atWord R22_76 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_18 : Correct (atWord R22_76 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_19 : Correct (atWord R22_76 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_20 : Correct (atWord R22_76 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_21 : Correct (atWord R22_76 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_76_22 : Correct (atWord R22_76 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_76 : wt ((2^2328464345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2328464345 (R22_76.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_76_0 (.step W22_76_1 (.step W22_76_2 (.step W22_76_3 (.step W22_76_4 (.step W22_76_5 (.step W22_76_6 (.step W22_76_7 (.step W22_76_8 (.step W22_76_9 (.step W22_76_10 (.step W22_76_11 (.step W22_76_12 (.step W22_76_13 (.step W22_76_14 (.step W22_76_15 (.step W22_76_16 (.step W22_76_17 (.step W22_76_18 (.step W22_76_19 (.step W22_76_20 (.step W22_76_21 (.step W22_76_22 (.nil _))))))))))))))))))))))))
private def R22_115 : RowInfo := ⟨2143861251406875,3522566345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,607602292396702,10716,1001042777873092,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125,1192772812295625,1709552012891250]⟩,⟨3536379000,3249331741242863,26831,1071721638684643,[1753775007186476,1631206456521476,1014649787826476,1757644322010851,545204851082726,231846899458976,1328549052908351,1077961441073351,1223422692792101,211566127099601,1557849519743351,1427609239731476,446080126819601,350853981244601]⟩,⟨130977000,1427865053731818,1,408441255124175,[]⟩,⟨1178793000,2137189844208167,23,254242843545912,[1346379959894034,1519014527445909,1366847025977784,1348999450517784]⟩,⟨196465500,1116566621463654,0,1466302104562436,[]⟩,⟨196465500,3955256460151326,1,1011111627676536,[]⟩,⟨1768189500,4153128779795686,1,754294405704376,[]⟩,⟨1768189500,2129791033120762,0,1518830196564649,[]⟩,⟨589396500,2959853679202836,1,1994170509774650,[]⟩,⟨589396500,2528323877337100,1,203839661625249,[]⟩,⟨196465500,2454674038177375,1,1568719402111367,[]⟩,⟨196465500,3479418633445608,0,1404967198693266,[]⟩,⟨353637900,4080775532615609,0,798462545611489,[]⟩,⟨1768189500,3202092311436455,1,661683921009022,[]⟩,⟨589396500,2869187152047373,1,974837890325453,[]⟩,⟨196465500,2782532263287455,0,2060306615922048,[]⟩,⟨130977000,1254615945178950,0,205189674803828,[]⟩,⟨1746360,833158018381499,1,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_115_0 : Correct (atWord R22_115 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))
















private theorem W22_115_1 : Correct (atWord R22_115 1) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
















private theorem W22_115_2 : Correct (atWord R22_115 2) := valid_of_gate _ 15 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_115_3 : Correct (atWord R22_115 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_115_4 : Correct (atWord R22_115 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_115_5 : Correct (atWord R22_115 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_6 : Correct (atWord R22_115 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_7 : Correct (atWord R22_115 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_8 : Correct (atWord R22_115 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_9 : Correct (atWord R22_115 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_10 : Correct (atWord R22_115 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_11 : Correct (atWord R22_115 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_12 : Correct (atWord R22_115 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_13 : Correct (atWord R22_115 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_14 : Correct (atWord R22_115 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_15 : Correct (atWord R22_115 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_16 : Correct (atWord R22_115 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_17 : Correct (atWord R22_115 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_18 : Correct (atWord R22_115 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_19 : Correct (atWord R22_115 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_20 : Correct (atWord R22_115 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_21 : Correct (atWord R22_115 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_115_22 : Correct (atWord R22_115 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_115 : wt ((2^3522566345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3522566345 (R22_115.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_115_0 (.step W22_115_1 (.step W22_115_2 (.step W22_115_3 (.step W22_115_4 (.step W22_115_5 (.step W22_115_6 (.step W22_115_7 (.step W22_115_8 (.step W22_115_9 (.step W22_115_10 (.step W22_115_11 (.step W22_115_12 (.step W22_115_13 (.step W22_115_14 (.step W22_115_15 (.step W22_115_16 (.step W22_115_17 (.step W22_115_18 (.step W22_115_19 (.step W22_115_20 (.step W22_115_21 (.step W22_115_22 (.nil _))))))))))))))))))))))))
private def R22_153 : RowInfo := ⟨2143861251406875,4686050345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3688822792254202,37,397791776394967,[2106410158710592,871720399048717,741125768646217,1442734364053717,1484785827649342,1117560623066842,13161666375592,1310860016214967,344420444631217]⟩,⟨3536379000,3212208602690362,45,1053160069408393,[397996344581518,1501219806767143,1355942018878393,627684110389018,362795460958393,73995316592143,1771327144672768,48376946548393,1022807920706518]⟩,⟨130977000,1075195237483068,0,232106346999800,[]⟩,⟨1178793000,429525470793167,0,1544271908245287,[]⟩,⟨196465500,4272033398426154,1,900174241636811,[]⟩,⟨196465500,3639709782455076,1,853338288828411,[]⟩,⟨1768189500,3874705240651937,14,615082636132501,[1492551062342538,460656558049413,873016907886288,893719099238163]⟩,⟨1768189500,3002184789104513,10,1955027074556524,[872114883630968,1260078732293468,1849629932147843,319031157435968]⟩,⟨589396500,2310198754534087,1,1669343047440275,[]⟩,⟨589396500,2342708184574601,1,111031815243999,[]⟩,⟨196465500,579955541276125,1,631360153660742,[]⟩,⟨196465500,676621672731858,0,3568718336391,[]⟩,⟨353637900,4006529255510609,0,761339407058989,[928524592417114]⟩,⟨1768189500,28063965197705,15,1218530999296522,[1102474912187804,1163518739414054,925928993380304,801861322035929]⟩,⟨589396500,1532754164157373,0,306621396380453,[]⟩,⟨196465500,3116640510259954,1,83499488001423,[]⟩,⟨130977000,1922832439123950,0,539297921776328,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_153_0 : Correct (atWord R22_153 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_153_1 : Correct (atWord R22_153 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_153_2 : Correct (atWord R22_153 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_153_3 : Correct (atWord R22_153 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_4 : Correct (atWord R22_153 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_5 : Correct (atWord R22_153 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_6 : Correct (atWord R22_153 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_153_7 : Correct (atWord R22_153 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_153_8 : Correct (atWord R22_153 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_153_9 : Correct (atWord R22_153 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_10 : Correct (atWord R22_153 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_11 : Correct (atWord R22_153 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_12 : Correct (atWord R22_153 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_153_13 : Correct (atWord R22_153 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_153_14 : Correct (atWord R22_153 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_153_15 : Correct (atWord R22_153 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_16 : Correct (atWord R22_153 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_17 : Correct (atWord R22_153 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_18 : Correct (atWord R22_153 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_19 : Correct (atWord R22_153 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_20 : Correct (atWord R22_153 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_21 : Correct (atWord R22_153 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_153_22 : Correct (atWord R22_153 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_153 : wt ((2^4686050345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4686050345 (R22_153.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_153_0 (.step W22_153_1 (.step W22_153_2 (.step W22_153_3 (.step W22_153_4 (.step W22_153_5 (.step W22_153_6 (.step W22_153_7 (.step W22_153_8 (.step W22_153_9 (.step W22_153_10 (.step W22_153_11 (.step W22_153_12 (.step W22_153_13 (.step W22_153_14 (.step W22_153_15 (.step W22_153_16 (.step W22_153_17 (.step W22_153_18 (.step W22_153_19 (.step W22_153_20 (.step W22_153_21 (.step W22_153_22 (.nil _))))))))))))))))))))))))
private def R22_154 : RowInfo := ⟨2143861251406875,4716668345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,384863461081702,729,889673362215592,[1985759958414967,1669867877927467,1233007354466842,1322084163758092,139072055121217,1609442208887467,2036372717486842,2109007495093717,836302030451842]⟩,⟨3536379000,1857214045524112,134,375662790825268,[1251828531289018,1129988421242143,678444740295268,1481516297096518,2135425326840268,1540359289415893,481298079973393,1821006812430268,345310642123393]⟩,⟨130977000,3209775704251819,0,1299396580384175,[]⟩,⟨1178793000,2415613383351917,1,393454613117787,[]⟩,⟨196465500,3678063181586154,1,603189133216811,[]⟩,⟨196465500,2841562303576326,0,454264549389036,[]⟩,⟨1768189500,143829816125687,30,893506175276251,[174679643728788,1592912283900663,473943168446913,1719708932031288]⟩,⟨1768189500,2686638111408262,2,1797253735708399,[844272529716593,619704592262843,2128053471291593,291188803521593]⟩,⟨589396500,2180267769600337,0,1604377554973400,[]⟩,⟨589396500,4143180404370851,1,1011267925142124,[]⟩,⟨196465500,2900151700807375,0,1791458233426367,[]⟩,⟨196465500,3423733925616858,1,1377124844778891,[]⟩,⟨353637900,1296540141178109,1,1550206101299614,[]⟩,⟨1768189500,2088398154861454,31,104836842721522,[666278034195929,421055968364054,1714795687620929,365664444044054]⟩,⟨589396500,4205620139937372,1,1643054384270453,[]⟩,⟨196465500,2448424016314955,1,1893252492435798,[]⟩,⟨130977000,586399451233950,0,2014942679238203,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_154_0 : Correct (atWord R22_154 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_154_1 : Correct (atWord R22_154 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_154_2 : Correct (atWord R22_154 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_154_3 : Correct (atWord R22_154 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_4 : Correct (atWord R22_154 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_5 : Correct (atWord R22_154 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_6 : Correct (atWord R22_154 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_154_7 : Correct (atWord R22_154 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_154_8 : Correct (atWord R22_154 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_154_9 : Correct (atWord R22_154 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_10 : Correct (atWord R22_154 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_11 : Correct (atWord R22_154 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_12 : Correct (atWord R22_154 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_13 : Correct (atWord R22_154 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_154_14 : Correct (atWord R22_154 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_154_15 : Correct (atWord R22_154 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_16 : Correct (atWord R22_154 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_17 : Correct (atWord R22_154 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_18 : Correct (atWord R22_154 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_19 : Correct (atWord R22_154 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_20 : Correct (atWord R22_154 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_21 : Correct (atWord R22_154 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_154_22 : Correct (atWord R22_154 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_154 : wt ((2^4716668345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4716668345 (R22_154.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_154_0 (.step W22_154_1 (.step W22_154_2 (.step W22_154_3 (.step W22_154_4 (.step W22_154_5 (.step W22_154_6 (.step W22_154_7 (.step W22_154_8 (.step W22_154_9 (.step W22_154_10 (.step W22_154_11 (.step W22_154_12 (.step W22_154_13 (.step W22_154_14 (.step W22_154_15 (.step W22_154_16 (.step W22_154_17 (.step W22_154_18 (.step W22_154_19 (.step W22_154_20 (.step W22_154_21 (.step W22_154_22 (.nil _))))))))))))))))))))))))
private def R22_188 : RowInfo := ⟨2143861251406875,5757680345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3818753777187953,2,462757268861842,[27514399770592,936685891515592,806091261113092,1507699856520592,1549751320116217]⟩,⟨3536379000,2952346632822863,48,923229084474643,[268065359647768,1371288821833393,1226011033944643,497753125455268,232864476024643]⟩,⟨130977000,2894229026555568,1,1141623241536050,[]⟩,⟨1178793000,1339042365329416,3,1999030355513412,[1773296053247784,1333398834683409,2100029012389659,1775915543871534]⟩,⟨196465500,633965820281155,0,1225001703971186,[]⟩,⟨196465500,1430883038581326,1,1892786168298411,[]⟩,⟨1768189500,1925740466645686,0,1784461500536251,[1267628334545626,2101649588848126,361604370466876,1293887086440001,624233999823751]⟩,⟨1768189500,533496075363262,33,720682717685899,[1370064913957774,421283285107774,1910137547374024,1642765795535899,1258818365364649]⟩,⟨589396500,2050336784666586,1,1539412062506525,[]⟩,⟨589396500,1043398335237100,0,1605238141982124,[]⟩,⟨196465500,320093571408624,0,501429168726992,[]⟩,⟨196465500,2495655461804358,0,913085612872641,[]⟩,⟨353637900,3486805315775609,0,501477437191489,[]⟩,⟨1768189500,3536200558408954,21,828738044495272,[64267639300897,2129453768247772,1476267875568397,1190406434332147,893923911436522]⟩,⟨589396500,753168254554872,0,2060689692986078,[]⟩,⟨196465500,1167675736253704,1,1252878352405173,[]⟩,⟨130977000,2312625393925200,0,734194399176953,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_188_0 : Correct (atWord R22_188 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_188_1 : Correct (atWord R22_188 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_188_2 : Correct (atWord R22_188 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_188_3 : Correct (atWord R22_188 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_188_4 : Correct (atWord R22_188 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_188_5 : Correct (atWord R22_188 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_6 : Correct (atWord R22_188 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_188_7 : Correct (atWord R22_188 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_188_8 : Correct (atWord R22_188 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_188_9 : Correct (atWord R22_188 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_10 : Correct (atWord R22_188 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_11 : Correct (atWord R22_188 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_12 : Correct (atWord R22_188 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_13 : Correct (atWord R22_188 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_188_14 : Correct (atWord R22_188 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_188_15 : Correct (atWord R22_188 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_16 : Correct (atWord R22_188 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_17 : Correct (atWord R22_188 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_18 : Correct (atWord R22_188 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_19 : Correct (atWord R22_188 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_20 : Correct (atWord R22_188 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_21 : Correct (atWord R22_188 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_188_22 : Correct (atWord R22_188 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_188 : wt ((2^5757680345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5757680345 (R22_188.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_188_0 (.step W22_188_1 (.step W22_188_2 (.step W22_188_3 (.step W22_188_4 (.step W22_188_5 (.step W22_188_6 (.step W22_188_7 (.step W22_188_8 (.step W22_188_9 (.step W22_188_10 (.step W22_188_11 (.step W22_188_12 (.step W22_188_13 (.step W22_188_14 (.step W22_188_15 (.step W22_188_16 (.step W22_188_17 (.step W22_188_18 (.step W22_188_19 (.step W22_188_20 (.step W22_188_21 (.step W22_188_22 (.nil _))))))))))))))))))))))))
private def R22_196 : RowInfo := ⟨2143861251406875,6002624345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3113414144690452,25,110087452613092,[1206174048812467,890281968324967,453421444864342,542498254155592]⟩,⟨3536379000,687835181120362,21,1934834610030268,[667139099087143,545298989040268,93755308093393,896826864894643]⟩,⟨130977000,2819982749450569,1,1104500102983550,[]⟩,⟨1178793000,76855654544417,16,1367937000120912,[1241463498859662,1317261612411537,1696013411909037,1007678124537162]⟩,⟨196465500,169926588374905,1,992982088018061,[]⟩,⟨196465500,3621148213178827,1,844057504190286,[]⟩,⟨1768189500,2092794590131937,6,1867988562279376,[1044889503230626,1266378971416876,445131432210001,1071148255125001]⟩,⟨1768189500,2296845156607012,13,1602357258307774,[1639207668463399,1609223718787774,647950836589024,1911908550041524]⟩,⟨589396500,1010888905196586,1,1019688122771525,[]⟩,⟨589396500,2584008585165850,0,231682015539624,[]⟩,⟨196465500,1730772836403624,0,1206768801224492,[]⟩,⟨196465500,3033940970815608,1,1182228367378266,[]⟩,⟨353637900,3245504915184358,1,380827236895864,[19590103417179]⟩,⟨1768189500,2867984064463955,1,494629797522772,[955222964560897,1182813735159022,1142159628595897,2081361759592147]⟩,⟨589396500,697483546726122,0,2032847339071703,[]⟩,⟨196465500,109666287507454,0,723873628032048,[]⟩,⟨130977000,196606496432701,0,1820046201837578,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_196_0 : Correct (atWord R22_196 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_196_1 : Correct (atWord R22_196 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_196_2 : Correct (atWord R22_196 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_196_3 : Correct (atWord R22_196 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_196_4 : Correct (atWord R22_196 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_196_5 : Correct (atWord R22_196 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_6 : Correct (atWord R22_196 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_196_7 : Correct (atWord R22_196 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_196_8 : Correct (atWord R22_196 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_196_9 : Correct (atWord R22_196 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_10 : Correct (atWord R22_196 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_11 : Correct (atWord R22_196 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_12 : Correct (atWord R22_196 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_196_13 : Correct (atWord R22_196 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_196_14 : Correct (atWord R22_196 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_196_15 : Correct (atWord R22_196 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_16 : Correct (atWord R22_196 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_17 : Correct (atWord R22_196 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_18 : Correct (atWord R22_196 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_19 : Correct (atWord R22_196 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_20 : Correct (atWord R22_196 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_21 : Correct (atWord R22_196 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_196_22 : Correct (atWord R22_196 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_196 : wt ((2^6002624345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6002624345 (R22_196.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_196_0 (.step W22_196_1 (.step W22_196_2 (.step W22_196_3 (.step W22_196_4 (.step W22_196_5 (.step W22_196_6 (.step W22_196_7 (.step W22_196_8 (.step W22_196_9 (.step W22_196_10 (.step W22_196_11 (.step W22_196_12 (.step W22_196_13 (.step W22_196_14 (.step W22_196_15 (.step W22_196_16 (.step W22_196_17 (.step W22_196_18 (.step W22_196_19 (.step W22_196_20 (.step W22_196_21 (.step W22_196_22 (.nil _))))))))))))))))))))))))
private def R22_197 : RowInfo := ⟨2143861251406875,6033242345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,4097177316331702,11,601969038433717,[1085523848516842,1688429447203717,945303030684967,421848053859967]⟩,⟨3536379000,3620563126767863,4,1257337331447143,[1520971285794643,174067603515268,1560119280917143,1750659051602143]⟩,⟨130977000,666840713405568,0,27929084961050,[]⟩,⟨1178793000,2062943567103166,6,217119704993412,[1928241562080912,1391507889516537,545196116781537,1694456187758412]⟩,⟨196465500,3863678874348655,0,695996979598061,[]⟩,⟨196465500,2823000734300076,0,444983764750911,[]⟩,⟨1768189500,2649641668419436,29,2550850016251,[1017047149316251,626004831386251,723554971353751,1043305901210626]⟩,⟨1768189500,1981298478910762,15,1444583919459649,[868902543499024,1757716272997774,490177497740899,1141603425077149]⟩,⟨589396500,880957920262837,1,954722630304650,[]⟩,⟨589396500,96758302148351,0,1131918125437749,[]⟩,⟨196465500,4050968995934875,0,223005629583242,[]⟩,⟨196465500,1493330720886859,1,411923242413891,[]⟩,⟨353637900,535515800851858,1,1169693931136489,[1030613223436489]⟩,⟨1768189500,640595751313954,29,1524796892354647,[1066592380218397,1600449043874647,28465472020897,48869923842772]⟩,⟨589396500,3370349522506123,1,1225419075554828,[]⟩,⟨196465500,3729172296376205,0,389765381059548,[]⟩,⟨130977000,3147896011356451,0,1151829707892578,[]⟩,⟨1746360,1612743927983999,1,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_197_0 : Correct (atWord R22_197 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_197_1 : Correct (atWord R22_197 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_197_2 : Correct (atWord R22_197 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_197_3 : Correct (atWord R22_197 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_197_4 : Correct (atWord R22_197 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_197_5 : Correct (atWord R22_197 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_6 : Correct (atWord R22_197 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_197_7 : Correct (atWord R22_197 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_197_8 : Correct (atWord R22_197 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_197_9 : Correct (atWord R22_197 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_10 : Correct (atWord R22_197 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_11 : Correct (atWord R22_197 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_12 : Correct (atWord R22_197 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_197_13 : Correct (atWord R22_197 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_197_14 : Correct (atWord R22_197 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_197_15 : Correct (atWord R22_197 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_16 : Correct (atWord R22_197 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_17 : Correct (atWord R22_197 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_18 : Correct (atWord R22_197 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_19 : Correct (atWord R22_197 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_20 : Correct (atWord R22_197 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_21 : Correct (atWord R22_197 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_197_22 : Correct (atWord R22_197 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_197 : wt ((2^6033242345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6033242345 (R22_197.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_197_0 (.step W22_197_1 (.step W22_197_2 (.step W22_197_3 (.step W22_197_4 (.step W22_197_5 (.step W22_197_6 (.step W22_197_7 (.step W22_197_8 (.step W22_197_9 (.step W22_197_10 (.step W22_197_11 (.step W22_197_12 (.step W22_197_13 (.step W22_197_14 (.step W22_197_15 (.step W22_197_16 (.step W22_197_17 (.step W22_197_18 (.step W22_197_19 (.step W22_197_20 (.step W22_197_21 (.step W22_197_22 (.nil _))))))))))))))))))))))))
private def R23_7 : RowInfo := ⟨49308808782358125,215822345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,87308692381760409,0,18625252805672467,[]⟩,⟨3536379000,29640962698242918,1,24654556237222847,[]⟩,⟨707275800,51613653352207561,1,41953831009785154,[]⟩,⟨235758600,85768765036305671,0,25208364652437165,[]⟩,⟨1178793000,63574525640206459,1,12021524816889872,[]⟩,⟨196465500,43539574206670938,0,47991804567614172,[]⟩,⟨353637900,87309953781126471,1,25006569633826834,[]⟩,⟨353637900,67346356292060670,1,31059133707187730,[]⟩,⟨1768189500,73654869177037278,1,44506005309852997,[]⟩,⟨196465500,73115175913538458,1,37047072444356052,[]⟩,⟨117879300,72344880182763631,1,8388242535592139,[]⟩,⟨39293100,71760208185478380,0,28034949548210670,[]⟩,⟨1768189500,75654888421287188,0,5360343061273387,[]⟩,⟨1768189500,35151801907540578,0,11800974803276867,[]⟩,⟨353637900,75588540128161590,1,34418009776509469,[]⟩,⟨117879300,46742108072931521,1,14859968343443310,[]⟩,⟨392931000,74573160267114918,0,43584183695717522,[]⟩,⟨130977000,74856199011913348,1,43222191663030687,[]⟩,⟨1746360,84960276097662000,1,49273929974240774,[]⟩,⟨83160,84703442637948749,0,31713974757501750,[]⟩,⟨3960,21438612514068750,1,2255515787621249,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_7_0 : Correct (atWord R23_7 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_1 : Correct (atWord R23_7 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_2 : Correct (atWord R23_7 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_3 : Correct (atWord R23_7 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_4 : Correct (atWord R23_7 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_5 : Correct (atWord R23_7 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_6 : Correct (atWord R23_7 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_7 : Correct (atWord R23_7 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_8 : Correct (atWord R23_7 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_9 : Correct (atWord R23_7 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_10 : Correct (atWord R23_7 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_11 : Correct (atWord R23_7 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_12 : Correct (atWord R23_7 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_13 : Correct (atWord R23_7 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_14 : Correct (atWord R23_7 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_15 : Correct (atWord R23_7 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_16 : Correct (atWord R23_7 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_17 : Correct (atWord R23_7 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_18 : Correct (atWord R23_7 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_19 : Correct (atWord R23_7 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_20 : Correct (atWord R23_7 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_21 : Correct (atWord R23_7 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_22 : Correct (atWord R23_7 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_7_23 : Correct (atWord R23_7 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_7 : wt ((2^215822345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 215822345 (R23_7.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_7_0 (.step W23_7_1 (.step W23_7_2 (.step W23_7_3 (.step W23_7_4 (.step W23_7_5 (.step W23_7_6 (.step W23_7_7 (.step W23_7_8 (.step W23_7_9 (.step W23_7_10 (.step W23_7_11 (.step W23_7_12 (.step W23_7_13 (.step W23_7_14 (.step W23_7_15 (.step W23_7_16 (.step W23_7_17 (.step W23_7_18 (.step W23_7_19 (.step W23_7_20 (.step W23_7_21 (.step W23_7_22 (.step W23_7_23 (.nil _)))))))))))))))))))))))))
private def R23_45 : RowInfo := ⟨49308808782358125,1379306345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,64663577864735408,53,45892198072483717,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375]⟩,⟨3536379000,77585496138796669,44,25044349192024097,[31894072977173329,11917090718278954,18252821310898954,13597087664942704,25338887335883329]⟩,⟨707275800,39214525075672561,0,25034960614483279,[]⟩,⟨235758600,44654889089411921,0,28233900444465915,[]⟩,⟨1178793000,87147718621043958,11,28095843810122372,[7386087698977997,12096974360104247,1159213381914872]⟩,⟨196465500,16680983463937188,1,6692312927957922,[]⟩,⟨353637900,29657719609093971,0,34769955073134334,[]⟩,⟨353637900,48617732892324420,1,4543931996064605,[]⟩,⟨1768189500,19510771598216028,2,11002372766221747,[23681007660741585,28285484301887835,8045104370976585,23123805267494085,17739674262122835]⟩,⟨196465500,35769298529723458,1,48388191272144802,[]⟩,⟨117879300,57402816915382381,0,917210901901514,[]⟩,⟨39293100,3008155586248381,1,32248425773919420,[]⟩,⟨1768189500,42912280217982189,56,14715373976503387,[34293734501957940,21039840086967315,22891905346716690,40386591489049815,25949079862407315]⟩,⟨1768189500,89351584194190578,48,28181559689567492,[37265626465136719,10513238188862344,19721950784623594,32777751178241719,2319655205651719]⟩,⟨353637900,71189448209690341,0,6492128800391344,[]⟩,⟨117879300,33600517025346521,0,12576895322464560,[]⟩,⟨392931000,42164660310782418,0,48818546231620022,[]⟩,⟨130977000,18057797026588348,1,4103684413333812,[]⟩,⟨1746360,88858205645674500,0,34072004736992024,[]⟩,⟨83160,3236715084487499,1,33857836008908625,[]⟩,⟨3960,72891282547833750,1,8687099541841874,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_45_0 : Correct (atWord R23_45 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_45_1 : Correct (atWord R23_45 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_45_2 : Correct (atWord R23_45 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_45_3 : Correct (atWord R23_45 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_4 : Correct (atWord R23_45 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_45_5 : Correct (atWord R23_45 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_45_6 : Correct (atWord R23_45 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_7 : Correct (atWord R23_45 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_8 : Correct (atWord R23_45 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_45_9 : Correct (atWord R23_45 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_45_10 : Correct (atWord R23_45 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_11 : Correct (atWord R23_45 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_12 : Correct (atWord R23_45 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_45_13 : Correct (atWord R23_45 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_45_14 : Correct (atWord R23_45 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_45_15 : Correct (atWord R23_45 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_16 : Correct (atWord R23_45 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_17 : Correct (atWord R23_45 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_18 : Correct (atWord R23_45 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_19 : Correct (atWord R23_45 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_20 : Correct (atWord R23_45 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_21 : Correct (atWord R23_45 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_22 : Correct (atWord R23_45 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_45_23 : Correct (atWord R23_45 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_45 : wt ((2^1379306345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 1379306345 (R23_45.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_45_0 (.step W23_45_1 (.step W23_45_2 (.step W23_45_3 (.step W23_45_4 (.step W23_45_5 (.step W23_45_6 (.step W23_45_7 (.step W23_45_8 (.step W23_45_9 (.step W23_45_10 (.step W23_45_11 (.step W23_45_12 (.step W23_45_13 (.step W23_45_14 (.step W23_45_15 (.step W23_45_16 (.step W23_45_17 (.step W23_45_18 (.step W23_45_19 (.step W23_45_20 (.step W23_45_21 (.step W23_45_22 (.step W23_45_23 (.nil _)))))))))))))))))))))))))
private def R23_185 : RowInfo := ⟨49308808782358125,5665826345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,95197359324166658,0,41864337539537467,[28259661268946842,24268578471761842,22912920269126842,19020540468662467,39888672660210592]⟩,⟨3536379000,30810341562646668,3,10232216909576597,[14864673801943472,28124043216842222,35139569800622222,12544339038947222,19929763196040347]⟩,⟨707275800,69358513580302560,0,42250816118205154,[]⟩,⟨235758600,72590050850168171,1,1468117548113415,[]⟩,⟨1178793000,74024689142735209,13,36541357830816122,[13252688372899085,23359998357587210,45090706071962210]⟩,⟨196465500,57869105687935939,0,46581125302619172,[]⟩,⟨353637900,66168326375477721,0,33730507193664334,[]⟩,⟨353637900,4441198014849420,1,12469722077023355,[]⟩,⟨1768189500,29905250392916028,52,3336444655130497,[14906593876640497,40287574067772997,2478036352503622,42467747492261122,11272998769314247]⟩,⟨196465500,1987242446948459,1,48648053242012302,[]⟩,⟨117879300,33495515687572381,0,38272369070354639,[]⟩,⟨39293100,24576699085250880,1,23737946260758795,[]⟩,⟨1768189500,5102363602260939,60,4385860674270262,[20801121170417137,4026619203392137,15518039756044012,6362295113762137,43024651230095887]⟩,⟨1768189500,11912717173675579,57,40914796213074992,[18402564039572492,23068156513346867,17393384644419992,7842289560443117,41931064367762492]⟩,⟨353637900,42344769554397840,0,645234478372594,[]⟩,⟨117879300,77257327963086520,0,103520768824560,[]⟩,⟨392931000,26572942118732418,0,11008629615898772,[]⟩,⟨130977000,78475705020782098,1,15017887147768812,[]⟩,⟨1746360,86519447916867001,1,13607874609926399,[]⟩,⟨83160,37538495106997499,0,38145558511722375,[]⟩,⟨3960,60028115039392500,0,19406405798876249,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_185_0 : Correct (atWord R23_185 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_185_1 : Correct (atWord R23_185 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_185_2 : Correct (atWord R23_185 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_185_3 : Correct (atWord R23_185 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_4 : Correct (atWord R23_185 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_185_5 : Correct (atWord R23_185 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_185_6 : Correct (atWord R23_185 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_7 : Correct (atWord R23_185 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_8 : Correct (atWord R23_185 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_185_9 : Correct (atWord R23_185 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_185_10 : Correct (atWord R23_185 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_11 : Correct (atWord R23_185 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_12 : Correct (atWord R23_185 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_185_13 : Correct (atWord R23_185 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_185_14 : Correct (atWord R23_185 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_185_15 : Correct (atWord R23_185 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_16 : Correct (atWord R23_185 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_17 : Correct (atWord R23_185 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_18 : Correct (atWord R23_185 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_19 : Correct (atWord R23_185 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_20 : Correct (atWord R23_185 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_21 : Correct (atWord R23_185 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_22 : Correct (atWord R23_185 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_185_23 : Correct (atWord R23_185 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_185 : wt ((2^5665826345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 5665826345 (R23_185.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_185_0 (.step W23_185_1 (.step W23_185_2 (.step W23_185_3 (.step W23_185_4 (.step W23_185_5 (.step W23_185_6 (.step W23_185_7 (.step W23_185_8 (.step W23_185_9 (.step W23_185_10 (.step W23_185_11 (.step W23_185_12 (.step W23_185_13 (.step W23_185_14 (.step W23_185_15 (.step W23_185_16 (.step W23_185_17 (.step W23_185_18 (.step W23_185_19 (.step W23_185_20 (.step W23_185_21 (.step W23_185_22 (.step W23_185_23 (.nil _)))))))))))))))))))))))))
private def R23_187 : RowInfo := ⟨49308808782358125,5727062345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,32849048125242909,5,49279684465399342,[45169250879610592,34440318435146842,41047573452023092,18779240068071217,47916551372188717]⟩,⟨3536379000,53418332941119168,36,10816906341778472,[39031836999620972,24421010146230347,46443565489858472,19560612225369722,14082868874021597]⟩,⟨707275800,21766649955997561,1,48468941825748904,[]⟩,⟨235758600,59819691188108170,1,16521550231152165,[]⟩,⟨1178793000,62627885607117709,24,7260482297531747,[43619415708844085,37188367468393460,2259884967015335,5721994839410960]⟩,⟨196465500,52393442751442189,0,37411710080151672,[]⟩,⟨353637900,38084672060511470,1,23976402538994959,[]⟩,⟨353637900,60775560768268170,1,29917597196698355,[]⟩,⟨1768189500,64968054755752278,15,3716956825293622,[7936724613408622,46487138206040497,20009438533921747,37641739480436122,23904146661802372]⟩,⟨196465500,97059600279900959,1,21149088359247927,[]⟩,⟨117879300,27518690380619880,0,35283956416878389,[]⟩,⟨39293100,48038522650430880,1,24749551786314420,[]⟩,⟨1768189500,54606068862019688,39,18418407047115262,[9107332526379637,13771443073423387,40269892385923387,26826425240827762,1316805066362137]⟩,⟨1768189500,92395681555495579,3,12552718358964992,[9947769234240617,17982286531654367,8326058052971867,7962939760738742,13262720620594367]⟩,⟨353637900,47077969719841590,1,24450447075163219,[]⟩,⟨117879300,48356964599965270,0,11379674104146435,[]⟩,⟨392931000,10424376848394918,0,45811572008867522,[]⟩,⟨130977000,14104182770747099,1,36428657307923187,[]⟩,⟨1746360,19475059691052001,0,18675183022342649,[]⟩,⟨83160,50401662615438748,0,27426252254688000,[]⟩,⟨3960,30014057519696251,0,27981850804503749,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_187_0 : Correct (atWord R23_187 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_187_1 : Correct (atWord R23_187 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_187_2 : Correct (atWord R23_187 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_187_3 : Correct (atWord R23_187 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_4 : Correct (atWord R23_187 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W23_187_5 : Correct (atWord R23_187 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_187_6 : Correct (atWord R23_187 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_7 : Correct (atWord R23_187 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_8 : Correct (atWord R23_187 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_187_9 : Correct (atWord R23_187 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_187_10 : Correct (atWord R23_187 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_11 : Correct (atWord R23_187 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_12 : Correct (atWord R23_187 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W23_187_13 : Correct (atWord R23_187 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W23_187_14 : Correct (atWord R23_187 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_187_15 : Correct (atWord R23_187 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_16 : Correct (atWord R23_187 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_17 : Correct (atWord R23_187 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_18 : Correct (atWord R23_187 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_19 : Correct (atWord R23_187 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_20 : Correct (atWord R23_187 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_21 : Correct (atWord R23_187 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_22 : Correct (atWord R23_187 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_187_23 : Correct (atWord R23_187 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_187 : wt ((2^5727062345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 5727062345 (R23_187.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_187_0 (.step W23_187_1 (.step W23_187_2 (.step W23_187_3 (.step W23_187_4 (.step W23_187_5 (.step W23_187_6 (.step W23_187_7 (.step W23_187_8 (.step W23_187_9 (.step W23_187_10 (.step W23_187_11 (.step W23_187_12 (.step W23_187_13 (.step W23_187_14 (.step W23_187_15 (.step W23_187_16 (.step W23_187_17 (.step W23_187_18 (.step W23_187_19 (.step W23_187_20 (.step W23_187_21 (.step W23_187_22 (.step W23_187_23 (.nil _)))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G2222 (r : ℕ) (hr : r ∈ ([1042508345, 2328464345, 3522566345, 4686050345, 4716668345, 5757680345, 6002624345, 6033242345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_34
  · exact c22_76
  · exact c22_115
  · exact c22_153
  · exact c22_154
  · exact c22_188
  · exact c22_196
  · exact c22_197

set_option maxRecDepth 8192 in
theorem finite_G2223 (r : ℕ) (hr : r ∈ ([215822345, 1379306345, 5665826345, 5727062345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact c23_7
  · exact c23_45
  · exact c23_185
  · exact c23_187

end PascalCertified22
