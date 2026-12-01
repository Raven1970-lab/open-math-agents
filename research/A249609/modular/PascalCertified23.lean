import PascalCertCommon

namespace PascalCertified23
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
private def word24 : List (Bool × ℕ) :=
  [(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem falling24 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    word24.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 24 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123948) 35925) 1237940039285380274896191448) 168423870) 1237940039285380267664454628) 241276443495) 1237940039285373874308788128) 137272511800830) 1237940039282974228860479668) 34701806448704205) 1237940038872023560597810168) 4070384057007569520) 1237940006203668906324919228) 220984454979433717395) 1237938834536120113161491728) 5304713715525445812975) 1237921450509025222949347648) 50779532534302850198975) 1237835033974624357446139648) 157375898285941510732799) 1237780499435104208038580224) 96538966652493066239999) 1237914187268641389922484224) 0) := rfl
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
        have f24 := lift 23 _ f23 (by decide)
        rw [f24]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring



private theorem cert24 (a : ℕ) (cs : List (ℕ × ℕ)) (ha : 90 ≤ a)
    (h : FastChain 147926426347074375 (a-90) word24.reverse cs (0,0) (0,0)) :
    wt ((2^a).descFactorial 24 / 147926426347074375) % 2 = 0 := by
  have hf := falling24 (2^(a-90)) (2^90) (by positivity) (by decide)
  rw [← pow_add, Nat.sub_add_cancel ha] at hf
  rw [← fullEval 147926426347074375 24 a word24 ha (by decide) (by dsimp only [word24]; decide) hf]
  exact congrArg Prod.snd (h.sound)
private def R22_17 : RowInfo := ⟨2143861251406875,522002345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2816429036270453,4,2105456149809967,[1060286469556875,306139762025625]⟩,⟨3536379000,3119400756309113,6,1006756146217768,[714327127716476,591758577051476]⟩,⟨130977000,2337381948268069,1,863199702392300,[]⟩,⟨1178793000,448087040069417,7,1553552692883412,[1801138407162159,1973772974714034]⟩,⟨196465500,3585255335204904,1,556785210026186,[]⟩,⟨196465500,706981836807576,1,1530835567411536,[]⟩,⟨1768189500,1034785141385686,5,1338983837906251,[638718875635038,831887943574413]⟩,⟨1768189500,3039307927657012,2,1973588643832774,[370952513172218,452650468776593]⟩,⟨589396500,2829922694269086,3,1929205017307775,[1957836415767881,1928084325989756]⟩,⟨589396500,1878668952668351,7,2022873450697749,[125685767846418,1214991403121418]⟩,⟨196465500,2324743053243624,1,1503753909644492,[]⟩,⟨196465500,101213025168109,1,1859725645961391,[]⟩,⟨353637900,3820913562748108,1,668531560677739,[]⟩,⟨1768189500,2812299356635205,4,466787443608397,[397135279690304,1376976786090929]⟩,⟨589396500,2479394197246123,4,779941412924828,[1896053629743227,1374275263478852]⟩,⟨196465500,3951911127691205,0,501134796717048,[]⟩,⟨130977000,3593373673986450,0,1374568539207578,[]⟩,⟨1746360,3561708701990249,1,432205208191800,[]⟩,⟨83160,3892549027736251,0,508397811673499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_17_0 : Correct (atWord R22_17 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_17_1 : Correct (atWord R22_17 1) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_17_2 : Correct (atWord R22_17 2) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_17_3 : Correct (atWord R22_17 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_17_4 : Correct (atWord R22_17 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_17_5 : Correct (atWord R22_17 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_6 : Correct (atWord R22_17 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_17_7 : Correct (atWord R22_17 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_17_8 : Correct (atWord R22_17 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_17_9 : Correct (atWord R22_17 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_17_10 : Correct (atWord R22_17 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_17_11 : Correct (atWord R22_17 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_12 : Correct (atWord R22_17 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_13 : Correct (atWord R22_17 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_17_14 : Correct (atWord R22_17 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_17_15 : Correct (atWord R22_17 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_17_16 : Correct (atWord R22_17 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_17 : Correct (atWord R22_17 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_18 : Correct (atWord R22_17 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_19 : Correct (atWord R22_17 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_20 : Correct (atWord R22_17 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_21 : Correct (atWord R22_17 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_17_22 : Correct (atWord R22_17 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_17 : wt ((2^522002345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 522002345 (R22_17.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_17_0 (.step W22_17_1 (.step W22_17_2 (.step W22_17_3 (.step W22_17_4 (.step W22_17_5 (.step W22_17_6 (.step W22_17_7 (.step W22_17_8 (.step W22_17_9 (.step W22_17_10 (.step W22_17_11 (.step W22_17_12 (.step W22_17_13 (.step W22_17_14 (.step W22_17_15 (.step W22_17_16 (.step W22_17_17 (.step W22_17_18 (.step W22_17_19 (.step W22_17_20 (.step W22_17_21 (.step W22_17_22 (.nil _))))))))))))))))))))))))
private def R22_19 : RowInfo := ⟨2143861251406875,583238345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,496232876739202,4,945358070044342,[1060286469556875,306139762025625]⟩,⟨3536379000,409411641976612,3,1795622840458393,[473026727125226,44192283402101]⟩,⟨130977000,2318820378991818,0,853918917754175,[]⟩,⟨1178793000,132540362373166,5,1395779354035287,[873059943349659,1351960403959659]⟩,⟨196465500,2397314901524904,1,2106676244593061,[]⟩,⟨196465500,3398409381863826,1,732688088532786,[]⟩,⟨1768189500,2148479297960687,0,1895830916193751,[146837289814413,952538143870038]⟩,⟨1768189500,2408214572264513,7,1658041966136524,[315267805343468,1315763440122218]⟩,⟨589396500,2570060724401587,7,1799274032374025,[417226165839131,81208183002881]⟩,⟨589396500,1191890889447101,6,1679484419087124,[2139616034319543,1085060418187668]⟩,⟨196465500,2677412869492374,1,1680088817768867,[]⟩,⟨196465500,1307715028124358,1,319115396032641,[]⟩,⟨353637900,2688657836896858,1,102403697752114,[]⟩,⟨1768189500,2645245233148955,2,383260381865272,[1668602775113429,2035912495397804]⟩,⟨589396500,3537403645992372,2,1308946137297953,[2118792461058227,65684629503227]⟩,⟨196465500,2615478139801205,0,1976779554178923,[]⟩,⟨130977000,920507698206451,1,38135551317578,[]⟩,⟨1746360,443365063580248,1,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_19_0 : Correct (atWord R22_19 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_19_1 : Correct (atWord R22_19 1) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_19_2 : Correct (atWord R22_19 2) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_19_3 : Correct (atWord R22_19 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_19_4 : Correct (atWord R22_19 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_19_5 : Correct (atWord R22_19 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_6 : Correct (atWord R22_19 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_19_7 : Correct (atWord R22_19 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_19_8 : Correct (atWord R22_19 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_19_9 : Correct (atWord R22_19 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_19_10 : Correct (atWord R22_19 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_19_11 : Correct (atWord R22_19 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_12 : Correct (atWord R22_19 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_13 : Correct (atWord R22_19 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_19_14 : Correct (atWord R22_19 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_19_15 : Correct (atWord R22_19 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_19_16 : Correct (atWord R22_19 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_17 : Correct (atWord R22_19 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_18 : Correct (atWord R22_19 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_19 : Correct (atWord R22_19 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_20 : Correct (atWord R22_19 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_21 : Correct (atWord R22_19 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_19_22 : Correct (atWord R22_19 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_19 : wt ((2^583238345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 583238345 (R22_19.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_19_0 (.step W22_19_1 (.step W22_19_2 (.step W22_19_3 (.step W22_19_4 (.step W22_19_5 (.step W22_19_6 (.step W22_19_7 (.step W22_19_8 (.step W22_19_9 (.step W22_19_10 (.step W22_19_11 (.step W22_19_12 (.step W22_19_13 (.step W22_19_14 (.step W22_19_15 (.step W22_19_16 (.step W22_19_17 (.step W22_19_18 (.step W22_19_19 (.step W22_19_20 (.step W22_19_21 (.step W22_19_22 (.nil _))))))))))))))))))))))))
private def R22_20 : RowInfo := ⟨2143861251406875,613856345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1479996048380452,0,1437239655864967,[1060286469556875,306139762025625]⟩,⟨3536379000,3342139587624112,1,1118125561875268,[352376526829601,842339762280851]⟩,⟨130977000,165678342946818,1,1921209151138550,[]⟩,⟨1178793000,2118628274931917,1,244962058907787,[409020711443409,2112984744285909]⟩,⟨196465500,1803344684684905,1,1809691136173061,[]⟩,⟨196465500,2600261902985077,1,333614349093411,[]⟩,⟨1768189500,2705326376248187,5,30393203930626,[972827122607538,2084793869721288]⟩,⟨1768189500,2092667894568263,4,1500268627288399,[287425451429093,675389300091593]⟩,⟨589396500,2440129739467837,1,1734308539907150,[1558265169457775,1165795236960275]⟩,⟨589396500,2992363109243351,0,435859277578374,[2139449097474624,929694193170249]⟩,⟨196465500,709886526209875,0,696325646127617,[]⟩,⟨196465500,4054827281009359,1,1692671522475141,[]⟩,⟨353637900,4266391225378109,0,891270391992739,[]⟩,⟨1768189500,417856919998954,6,1413427476697147,[1232405897121554,1293449724347804]⟩,⟨589396500,1922547118958622,1,501517873781078,[1521018221904203,1375266161810453]⟩,⟨196465500,1947261645856205,1,1642671307206423,[]⟩,⟨130977000,3871797213130200,1,1513780308779453,[]⟩,⟨1746360,3171915747188999,0,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_20_0 : Correct (atWord R22_20 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_20_1 : Correct (atWord R22_20 1) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_20_2 : Correct (atWord R22_20 2) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_20_3 : Correct (atWord R22_20 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_20_4 : Correct (atWord R22_20 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_20_5 : Correct (atWord R22_20 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_6 : Correct (atWord R22_20 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_20_7 : Correct (atWord R22_20 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_20_8 : Correct (atWord R22_20 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_20_9 : Correct (atWord R22_20 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_20_10 : Correct (atWord R22_20 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_20_11 : Correct (atWord R22_20 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_12 : Correct (atWord R22_20 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_13 : Correct (atWord R22_20 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_20_14 : Correct (atWord R22_20 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_20_15 : Correct (atWord R22_20 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_20_16 : Correct (atWord R22_20 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_17 : Correct (atWord R22_20 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_18 : Correct (atWord R22_20 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_19 : Correct (atWord R22_20 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_20 : Correct (atWord R22_20 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_21 : Correct (atWord R22_20 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_20_22 : Correct (atWord R22_20 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_20 : wt ((2^613856345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 613856345 (R22_20.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_20_0 (.step W22_20_1 (.step W22_20_2 (.step W22_20_3 (.step W22_20_4 (.step W22_20_5 (.step W22_20_6 (.step W22_20_7 (.step W22_20_8 (.step W22_20_9 (.step W22_20_10 (.step W22_20_11 (.step W22_20_12 (.step W22_20_13 (.step W22_20_14 (.step W22_20_15 (.step W22_20_16 (.step W22_20_17 (.step W22_20_18 (.step W22_20_19 (.step W22_20_20 (.step W22_20_21 (.step W22_20_22 (.nil _))))))))))))))))))))))))
private def R22_28 : RowInfo := ⟨2143861251406875,858800345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,774656415882952,4,1084569839616217,[1060286469556875,306139762025625,574816136895000]⟩,⟨3536379000,1077628135921612,5,2129731087430893,[1531036175871476,795935839090226,1098176849569601]⟩,⟨130977000,91432065841819,1,1884086012586050,[]⟩,⟨1178793000,856441564146916,12,1757729954922162,[984429359007159,1769595712675284,698630532032784]⟩,⟨196465500,1339305452778654,1,1577671520219936,[]⟩,⟨196465500,502804574768827,1,1428746936392161,[]⟩,⟨1768189500,2872380499734436,7,113920265673751,[1149162030731913,423533419496913,1448425555450038]⟩,⟨1768189500,3856016975812013,5,238081916503399,[64686620114093,1983979934067218,1348467561689093]⟩,⟨589396500,1400681859997836,3,1214584600172150,[1038541229722775]⟩,⟨589396500,245250856358351,3,1206164402542749,[1990956543264624]⟩,⟨196465500,2120565791204874,1,1401665278625117,[]⟩,⟨196465500,305390287206858,1,1961814276980766,[]⟩,⟨353637900,4025090824786858,1,770620191697114,[]⟩,⟨1768189500,4037362928867705,12,1079319229724647,[2030553376000304,1785331310168429,935209778018429]⟩,⟨589396500,1866862411129872,1,473675519866703,[880644081873578]⟩,⟨196465500,889252197109954,1,1113666582833298,[]⟩,⟨130977000,1755778315637701,0,455770860033203,[]⟩,⟨1746360,3561708701990249,0,432205208191800,[]⟩,⟨83160,3892549027736251,0,508397811673499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_28_0 : Correct (atWord R22_28 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_28_1 : Correct (atWord R22_28 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_28_2 : Correct (atWord R22_28 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_28_3 : Correct (atWord R22_28 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_28_4 : Correct (atWord R22_28 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_28_5 : Correct (atWord R22_28 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_6 : Correct (atWord R22_28 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_28_7 : Correct (atWord R22_28 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_28_8 : Correct (atWord R22_28 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_28_9 : Correct (atWord R22_28 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_28_10 : Correct (atWord R22_28 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_28_11 : Correct (atWord R22_28 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_12 : Correct (atWord R22_28 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_13 : Correct (atWord R22_28 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_28_14 : Correct (atWord R22_28 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_28_15 : Correct (atWord R22_28 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_28_16 : Correct (atWord R22_28 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_17 : Correct (atWord R22_28 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_18 : Correct (atWord R22_28 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_19 : Correct (atWord R22_28 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_20 : Correct (atWord R22_28 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_21 : Correct (atWord R22_28 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_28_22 : Correct (atWord R22_28 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_28 : wt ((2^858800345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 858800345 (R22_28.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_28_0 (.step W22_28_1 (.step W22_28_2 (.step W22_28_3 (.step W22_28_4 (.step W22_28_5 (.step W22_28_6 (.step W22_28_7 (.step W22_28_8 (.step W22_28_9 (.step W22_28_10 (.step W22_28_11 (.step W22_28_12 (.step W22_28_13 (.step W22_28_14 (.step W22_28_15 (.step W22_28_16 (.step W22_28_17 (.step W22_28_18 (.step W22_28_19 (.step W22_28_20 (.step W22_28_21 (.step W22_28_22 (.nil _))))))))))))))))))))))))
private def R22_29 : RowInfo := ⟨2143861251406875,889418345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1758419587524203,12,1576451425436842,[1060286469556875,306139762025625,574816136895000]⟩,⟨3536379000,4010356081569112,5,1452233808847768,[1410385975575851,1594083317968976,1590058435390226]⟩,⟨130977000,2226012532610569,0,807514994563550,[]⟩,⟨1178793000,2842529476705667,7,606912659794662,[520390127100909,386758801594659,1765920765417159]⟩,⟨196465500,745335235938655,0,1280686411799936,[]⟩,⟨196465500,3992379598703827,0,1029673196952786,[]⟩,⟨1768189500,3429227578021936,2,392343804817501,[1975151863525038,1555789145348163,1049351816010663]⟩,⟨1768189500,3540470298115762,9,80308577655274,[36844266199718,1343605794036593,1626891100832843]⟩,⟨589396500,1270750875064087,2,1149619107705275,[973575737255900]⟩,⟨589396500,2045723076154600,1,2106400512440874,[1972394973988374]⟩,⟨196465500,153039447922375,1,417902106983867,[]⟩,⟨196465500,3052502540091859,1,1191509152016391,[]⟩,⟨353637900,1315101710454358,1,1559486885937739,[]⟩,⟨1768189500,1809974615717705,6,2109486324556522,[1594356498008429,1042868539118429,1724076472259054]⟩,⟨589396500,252005884096122,2,1810108507756703,[1604545283647328]⟩,⟨196465500,221035703164955,0,779558335860798,[]⟩,⟨130977000,419345327747701,1,1931415617495078,[]⟩,⟨1746360,2002536882785249,1,1796480549996175,[]⟩,⟨83160,384412434525001,0,898190766474749,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_29_0 : Correct (atWord R22_29 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_29_1 : Correct (atWord R22_29 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_29_2 : Correct (atWord R22_29 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_29_3 : Correct (atWord R22_29 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_29_4 : Correct (atWord R22_29 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_29_5 : Correct (atWord R22_29 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_6 : Correct (atWord R22_29 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_29_7 : Correct (atWord R22_29 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_29_8 : Correct (atWord R22_29 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_29_9 : Correct (atWord R22_29 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_29_10 : Correct (atWord R22_29 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_29_11 : Correct (atWord R22_29 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_12 : Correct (atWord R22_29 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_13 : Correct (atWord R22_29 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_29_14 : Correct (atWord R22_29 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_29_15 : Correct (atWord R22_29 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_29_16 : Correct (atWord R22_29 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_17 : Correct (atWord R22_29 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_18 : Correct (atWord R22_29 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_19 : Correct (atWord R22_29 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_20 : Correct (atWord R22_29 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_21 : Correct (atWord R22_29 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_29_22 : Correct (atWord R22_29 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_29 : wt ((2^889418345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 889418345 (R22_29.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_29_0 (.step W22_29_1 (.step W22_29_2 (.step W22_29_3 (.step W22_29_4 (.step W22_29_5 (.step W22_29_6 (.step W22_29_7 (.step W22_29_8 (.step W22_29_9 (.step W22_29_10 (.step W22_29_11 (.step W22_29_12 (.step W22_29_13 (.step W22_29_14 (.step W22_29_15 (.step W22_29_16 (.step W22_29_17 (.step W22_29_18 (.step W22_29_19 (.step W22_29_20 (.step W22_29_21 (.step W22_29_22 (.nil _))))))))))))))))))))))))
private def R22_37 : RowInfo := ⟨2143861251406875,1134362345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1053079955026703,28,1223781609188092,[1060286469556875,306139762025625,574816136895000,722764633655625]⟩,⟨3536379000,1745844629866612,10,319978082996518,[445184373210851,1547679394778351,1237388619141476,449053688035226]⟩,⟨130977000,2151766255505568,1,770391856011050,[]⟩,⟨1178793000,1580342765920667,16,2119680555809037,[1095798774664659,43369769984034,1728797626864659,1098418265288409]⟩,⟨196465500,281296004032405,0,1048666795846811,[]⟩,⟨196465500,1894922270487577,1,2124805784251536,[]⟩,⟨1768189500,3596281701508186,27,475870866560626,[7625520242538,2038389946530663,623151902538,1552654808545038]⟩,⟨1768189500,1016096876545762,10,961983118277149,[1957966686291593,508335176605343,1710418162575968,1404882960096593]⟩,⟨589396500,231302995594087,0,629895167970275,[]⟩,⟨589396500,3586333326083350,0,732844385998374,[]⟩,⟨196465500,1563718712917374,1,1123241739481367,[]⟩,⟨196465500,3590788049103108,1,1460651906522016,[]⟩,⟨353637900,1073801309863109,0,1438836685642114,[74692405709614]⟩,⟨1768189500,1141758121772705,25,1775378077584022,[248642725480304,1534750124939054,1603426271963429,2091890386735304]⟩,⟨589396500,196321176267372,0,1782266153842328,[]⟩,⟨196465500,3450748757232454,0,250553611487673,[]⟩,⟨130977000,2591048933068951,1,873406168748828,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_37_0 : Correct (atWord R22_37 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_37_1 : Correct (atWord R22_37 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_37_2 : Correct (atWord R22_37 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_37_3 : Correct (atWord R22_37 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_37_4 : Correct (atWord R22_37 4) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_37_5 : Correct (atWord R22_37 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_6 : Correct (atWord R22_37 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_37_7 : Correct (atWord R22_37 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_37_8 : Correct (atWord R22_37 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_37_9 : Correct (atWord R22_37 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_10 : Correct (atWord R22_37 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_11 : Correct (atWord R22_37 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_12 : Correct (atWord R22_37 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_37_13 : Correct (atWord R22_37 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_37_14 : Correct (atWord R22_37 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_37_15 : Correct (atWord R22_37 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_16 : Correct (atWord R22_37 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_17 : Correct (atWord R22_37 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_18 : Correct (atWord R22_37 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_19 : Correct (atWord R22_37 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_20 : Correct (atWord R22_37 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_21 : Correct (atWord R22_37 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_37_22 : Correct (atWord R22_37 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_37 : wt ((2^1134362345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1134362345 (R22_37.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_37_0 (.step W22_37_1 (.step W22_37_2 (.step W22_37_3 (.step W22_37_4 (.step W22_37_5 (.step W22_37_6 (.step W22_37_7 (.step W22_37_8 (.step W22_37_9 (.step W22_37_10 (.step W22_37_11 (.step W22_37_12 (.step W22_37_13 (.step W22_37_14 (.step W22_37_15 (.step W22_37_16 (.step W22_37_17 (.step W22_37_18 (.step W22_37_19 (.step W22_37_20 (.step W22_37_21 (.step W22_37_22 (.nil _))))))))))))))))))))))))
private def R22_200 : RowInfo := ⟨2143861251406875,6125096345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2760744328441702,10,2077613795895592,[723573247629967,1939010632433092,277086536739967]⟩,⟨3536379000,3843301958082863,1,1368706747104643,[1938606594510268,1204234698347143,1671488696574643]⟩,⟨130977000,2782859610898069,0,1085938533707300,[]⟩,⟨1178793000,3733484801965666,1,1052390322424662,[1844714500337787,1614246720831537,1380466734212787]⟩,⟨196465500,2081768223828655,1,1948902905744936,[]⟩,⟨196465500,428558297663826,1,1391623797839661,[]⟩,⟨1768189500,32460400468186,3,837821467447501,[933520087573126,848743662701251,1558825588785001]⟩,⟨1768189500,1034658445822013,3,971263902915274,[701848420012774,59332684220899,16857481196524]⟩,⟨589396500,491164965461586,1,759826152904025,[]⟩,⟨589396500,1210452458723350,0,1688765203725249,[]⟩,⟨196465500,2436112468901124,1,1559438617473242,[]⟩,⟨196465500,1159222473914359,1,244869118927641,[]⟩,⟨353637900,980993463481859,1,1392432762451489,[]⟩,⟨1768189500,2533875817491455,9,327575674036522,[1400700627190897,709493718614647,975105505109647]⟩,⟨589396500,2813502444218622,0,946995536411078,[]⟩,⟨196465500,1724522814541205,1,1531301891548923,[]⟩,⟨130977000,3426319550500200,0,1291041477464453,[]⟩,⟨1746360,1222950973182748,1,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_200_0 : Correct (atWord R22_200 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_200_1 : Correct (atWord R22_200 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_200_2 : Correct (atWord R22_200 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_200_3 : Correct (atWord R22_200 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_200_4 : Correct (atWord R22_200 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_200_5 : Correct (atWord R22_200 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_6 : Correct (atWord R22_200 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_200_7 : Correct (atWord R22_200 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_200_8 : Correct (atWord R22_200 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_200_9 : Correct (atWord R22_200 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_10 : Correct (atWord R22_200 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_11 : Correct (atWord R22_200 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_12 : Correct (atWord R22_200 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_13 : Correct (atWord R22_200 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_200_14 : Correct (atWord R22_200 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_200_15 : Correct (atWord R22_200 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_16 : Correct (atWord R22_200 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_17 : Correct (atWord R22_200 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_18 : Correct (atWord R22_200 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_19 : Correct (atWord R22_200 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_20 : Correct (atWord R22_200 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_21 : Correct (atWord R22_200 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_200_22 : Correct (atWord R22_200 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_200 : wt ((2^6125096345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6125096345 (R22_200.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_200_0 (.step W22_200_1 (.step W22_200_2 (.step W22_200_3 (.step W22_200_4 (.step W22_200_5 (.step W22_200_6 (.step W22_200_7 (.step W22_200_8 (.step W22_200_9 (.step W22_200_10 (.step W22_200_11 (.step W22_200_12 (.step W22_200_13 (.step W22_200_14 (.step W22_200_15 (.step W22_200_16 (.step W22_200_17 (.step W22_200_18 (.step W22_200_19 (.step W22_200_20 (.step W22_200_21 (.step W22_200_22 (.nil _))))))))))))))))))))))))
private def R22_201 : RowInfo := ⟨2143861251406875,6155714345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3744507500082953,1,425634130309342,[602923047334342,593296859904967,768968122560592]⟩,⟨3536379000,2488307400916613,15,691209468521518,[648577529810893,833003312822143,993991417991518]⟩,⟨130977000,629717574853068,0,9367515684800,[]⟩,⟨1178793000,1431850211710666,15,2045434278704037,[387631312152162,1688492997936537,229649439085287]⟩,⟨196465500,1487798006988655,1,1651917797324936,[]⟩,⟨196465500,3918133321598827,0,992550058400286,[]⟩,⟨1768189500,589307478755687,5,1116245006591251,[905677733658751,208369522670626,1837249127928751]⟩,⟨1768189500,719111768125762,1,813490564067149,[2075404546455274,207825238430899,2002945393755274]⟩,⟨589396500,361233980527837,3,694860660437150,[1716536015176631]⟩,⟨589396500,3010924678519600,1,445140062216499,[1035202662382668]⟩,⟨196465500,468586125618625,0,575675445831992,[]⟩,⟨196465500,3906334726799359,0,1618425245370141,[]⟩,⟨353637900,2558726851963109,0,37438205285239,[]⟩,⟨1768189500,306487504341455,0,1357742768868397,[1512070042848397,1127129027330272,2005272599941522]⟩,⟨589396500,1198645917184873,2,139567272894203,[949413596654477]⟩,⟨196465500,1056306320596204,0,1197193644576423,[]⟩,⟨130977000,2089886562610200,1,622824983519453,[]⟩,⟨1746360,3951501656791498,0,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_201_0 : Correct (atWord R22_201 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_201_1 : Correct (atWord R22_201 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_201_2 : Correct (atWord R22_201 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_201_3 : Correct (atWord R22_201 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_201_4 : Correct (atWord R22_201 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_201_5 : Correct (atWord R22_201 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_6 : Correct (atWord R22_201 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_201_7 : Correct (atWord R22_201 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_201_8 : Correct (atWord R22_201 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_201_9 : Correct (atWord R22_201 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_201_10 : Correct (atWord R22_201 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_201_11 : Correct (atWord R22_201 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_12 : Correct (atWord R22_201 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_13 : Correct (atWord R22_201 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_201_14 : Correct (atWord R22_201 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_201_15 : Correct (atWord R22_201 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_201_16 : Correct (atWord R22_201 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_17 : Correct (atWord R22_201 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_18 : Correct (atWord R22_201 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_19 : Correct (atWord R22_201 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_20 : Correct (atWord R22_201 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_21 : Correct (atWord R22_201 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_201_22 : Correct (atWord R22_201 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_201 : wt ((2^6155714345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6155714345 (R22_201.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_201_0 (.step W22_201_1 (.step W22_201_2 (.step W22_201_3 (.step W22_201_4 (.step W22_201_5 (.step W22_201_6 (.step W22_201_7 (.step W22_201_8 (.step W22_201_9 (.step W22_201_10 (.step W22_201_11 (.step W22_201_12 (.step W22_201_13 (.step W22_201_14 (.step W22_201_15 (.step W22_201_16 (.step W22_201_17 (.step W22_201_18 (.step W22_201_19 (.step W22_201_20 (.step W22_201_21 (.step W22_201_22 (.nil _))))))))))))))))))))))))
private def R22_209 : RowInfo := ⟨2143861251406875,6400658345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3039167867585452,1,72964314060592,[1781582696376217,546892936714342]⟩,⟨3536379000,223795949214113,0,1702814994077143,[1047651269250268,7013480029018]⟩,⟨130977000,555471297748068,0,2116105628539175,[]⟩,⟨1178793000,169663500925666,5,1414340923311537,[1594133315108412,138601963369662]⟩,⟨196465500,1023758775082405,1,1419898181371811,[]⟩,⟨196465500,1820675993382577,0,2087682645699036,[]⟩,⟨1768189500,756361602241937,3,1199772068334376,[682938902343751,1516960156646251]⟩,⟨1768189500,2482460849369513,2,1695165104689024,[200686049554024,1395765672110899]⟩,⟨589396500,3609508603871586,5,175136720702150,[1985678769682256,424597214613506]⟩,⟨589396500,263812425634600,3,1215445187180874,[515478722647668,1604784357922668]⟩,⟨196465500,1879265390613625,1,1281015078329492,[]⟩,⟨196465500,156897732996858,1,1887567999875766,[]⟩,⟨353637900,2317426451371858,0,2060649256396489,[]⟩,⟨1768189500,3925993513210205,7,1023634521895897,[259164116701522,180488994241522]⟩,⟨589396500,1142961209356122,5,111724918979828,[1840368921914477,93526983417602]⟩,⟨196465500,4286019374663705,1,668188920203298,[]⟩,⟨130977000,4261590167931450,1,1708676786180078,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_209_0 : Correct (atWord R22_209 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_209_1 : Correct (atWord R22_209 1) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_209_2 : Correct (atWord R22_209 2) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_209_3 : Correct (atWord R22_209 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_209_4 : Correct (atWord R22_209 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_209_5 : Correct (atWord R22_209 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_6 : Correct (atWord R22_209 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_209_7 : Correct (atWord R22_209 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_209_8 : Correct (atWord R22_209 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_209_9 : Correct (atWord R22_209 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_209_10 : Correct (atWord R22_209 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_209_11 : Correct (atWord R22_209 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_12 : Correct (atWord R22_209 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_13 : Correct (atWord R22_209 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_209_14 : Correct (atWord R22_209 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_209_15 : Correct (atWord R22_209 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_209_16 : Correct (atWord R22_209 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_17 : Correct (atWord R22_209 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_18 : Correct (atWord R22_209 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_19 : Correct (atWord R22_209 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_20 : Correct (atWord R22_209 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_21 : Correct (atWord R22_209 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_209_22 : Correct (atWord R22_209 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_209 : wt ((2^6400658345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6400658345 (R22_209.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_209_0 (.step W22_209_1 (.step W22_209_2 (.step W22_209_3 (.step W22_209_4 (.step W22_209_5 (.step W22_209_6 (.step W22_209_7 (.step W22_209_8 (.step W22_209_9 (.step W22_209_10 (.step W22_209_11 (.step W22_209_12 (.step W22_209_13 (.step W22_209_14 (.step W22_209_15 (.step W22_209_16 (.step W22_209_17 (.step W22_209_18 (.step W22_209_19 (.step W22_209_20 (.step W22_209_21 (.step W22_209_22 (.nil _))))))))))))))))))))))))
private def R22_216 : RowInfo := ⟨2143861251406875,6614984345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1350065063446702,3,1372274163398092,[937031294306842]⟩,⟨3536379000,3602001557491612,0,1248056546809018,[592892821982143]⟩,⟨130977000,2634367056688068,1,1011692256602300,[]⟩,⟨1178793000,1209111380395667,2,1934064863046537,[2113857254843412]⟩,⟨196465500,1153689760016155,0,1484863673838686,[]⟩,⟨196465500,521366144045077,1,1438027721030286,[]⟩,⟨1768189500,366568647440686,2,1004875590933751,[488042424943126]⟩,⟨1768189500,273634105495762,3,590751732752149,[1240133929024024]⟩,⟨589396500,2699991709335336,1,1864239524840900,[1688196154391525]⟩,⟨589396500,3950455767101,1,1085514202247124,[645242770736499]⟩,⟨196465500,969748496077375,1,826256631061367,[]⟩,⟨196465500,2235793491936859,0,783154627938891,[]⟩,⟨353637900,498392662299359,1,1151132361860239,[]⟩,⟨1768189500,1197442829601454,1,1803220431498397,[1038750026304022]⟩,⟨589396500,2702133028561122,1,891310828582328,[1910811176705453]⟩,⟨196465500,3896226419862454,1,473292442802673,[]⟩,⟨130977000,3482004258328950,0,1318883831378828,[]⟩,⟨1746360,2002536882785249,0,1796480549996175,[]⟩,⟨83160,384412434525001,0,898190766474749,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_216_0 : Correct (atWord R22_216 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_216_1 : Correct (atWord R22_216 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_216_2 : Correct (atWord R22_216 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_216_3 : Correct (atWord R22_216 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_216_4 : Correct (atWord R22_216 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_216_5 : Correct (atWord R22_216 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_6 : Correct (atWord R22_216 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_216_7 : Correct (atWord R22_216 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_216_8 : Correct (atWord R22_216 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_216_9 : Correct (atWord R22_216 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_216_10 : Correct (atWord R22_216 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_216_11 : Correct (atWord R22_216 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_12 : Correct (atWord R22_216 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_13 : Correct (atWord R22_216 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_216_14 : Correct (atWord R22_216 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_216_15 : Correct (atWord R22_216 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_216_16 : Correct (atWord R22_216 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_17 : Correct (atWord R22_216 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_18 : Correct (atWord R22_216 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_19 : Correct (atWord R22_216 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_20 : Correct (atWord R22_216 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_21 : Correct (atWord R22_216 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_216_22 : Correct (atWord R22_216 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_216 : wt ((2^6614984345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6614984345 (R22_216.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_216_0 (.step W22_216_1 (.step W22_216_2 (.step W22_216_3 (.step W22_216_4 (.step W22_216_5 (.step W22_216_6 (.step W22_216_7 (.step W22_216_8 (.step W22_216_9 (.step W22_216_10 (.step W22_216_11 (.step W22_216_12 (.step W22_216_13 (.step W22_216_14 (.step W22_216_15 (.step W22_216_16 (.step W22_216_17 (.step W22_216_18 (.step W22_216_19 (.step W22_216_20 (.step W22_216_21 (.step W22_216_22 (.nil _))))))))))))))))))))))))
private def R22_217 : RowInfo := ⟨2143861251406875,6645602345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2333828235087952,3,1864155749218717,[816381094011217]⟩,⟨3536379000,2247007000325363,1,570559268225893,[1446725008689643]⟩,⟨130977000,481225020643069,1,2078982489986675,[]⟩,⟨1178793000,3195199292954416,2,783247567919037,[656774066657787]⟩,⟨196465500,559719543176155,0,1187878565418686,[]⟩,⟨196465500,4010941167980076,1,1038953981590911,[]⟩,⟨1768189500,923415725728187,3,1283299130077501,[460200071028751]⟩,⟨1768189500,4245809930613263,3,432978393904024,[469828804059649]⟩,⟨589396500,2570060724401586,3,1799274032374025,[1623230661924650]⟩,⟨589396500,1804422675563350,3,1985750312145249,[626681201460249]⟩,⟨196465500,3289944655608625,0,1986354710826992,[]⟩,⟨196465500,695183242008109,0,12849502974516,[]⟩,⟨353637900,2076126050780608,1,1939999056100864,[994072490420304]⟩,⟨1768189500,3257777019265204,1,689526274923397,[1150119441961522]⟩,⟨589396500,1087276501527373,3,83882565065453,[490851127072328]⟩,⟨196465500,3228009925917454,1,139184195830173,[]⟩,⟨130977000,2145571270438950,1,650667337433828,[]⟩,⟨1746360,443365063580248,0,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_217_0 : Correct (atWord R22_217 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_217_1 : Correct (atWord R22_217 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_2 : Correct (atWord R22_217 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_217_3 : Correct (atWord R22_217 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_217_4 : Correct (atWord R22_217 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_217_5 : Correct (atWord R22_217 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_6 : Correct (atWord R22_217 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_217_7 : Correct (atWord R22_217 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_8 : Correct (atWord R22_217 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_9 : Correct (atWord R22_217 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_10 : Correct (atWord R22_217 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_217_11 : Correct (atWord R22_217 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_12 : Correct (atWord R22_217 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_217_13 : Correct (atWord R22_217 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_14 : Correct (atWord R22_217 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_217_15 : Correct (atWord R22_217 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_217_16 : Correct (atWord R22_217 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_17 : Correct (atWord R22_217 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_18 : Correct (atWord R22_217 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_19 : Correct (atWord R22_217 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_20 : Correct (atWord R22_217 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_21 : Correct (atWord R22_217 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_217_22 : Correct (atWord R22_217 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_217 : wt ((2^6645602345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6645602345 (R22_217.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_217_0 (.step W22_217_1 (.step W22_217_2 (.step W22_217_3 (.step W22_217_4 (.step W22_217_5 (.step W22_217_6 (.step W22_217_7 (.step W22_217_8 (.step W22_217_9 (.step W22_217_10 (.step W22_217_11 (.step W22_217_12 (.step W22_217_13 (.step W22_217_14 (.step W22_217_15 (.step W22_217_16 (.step W22_217_17 (.step W22_217_18 (.step W22_217_19 (.step W22_217_20 (.step W22_217_21 (.step W22_217_22 (.nil _))))))))))))))))))))))))
private def R23_16 : RowInfo := ⟨49308808782358125,491384345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,48997613395580408,1,14476742072430592,[7491870223777500]⟩,⟨3536379000,58485641353535418,0,30501450559241597,[11810455020270829]⟩,⟨707275800,30397779669453811,0,7763420402932654,[9146101533291459]⟩,⟨235758600,19726701551408170,0,17913667926870915,[]⟩,⟨1178793000,63741579763692709,0,9961190627226122,[39192481436458460]⟩,⟨196465500,81071067283248438,1,45318938591834172,[]⟩,⟨353637900,95996768202411470,1,16486809336028084,[]⟩,⟨353637900,22854274736889420,0,4525370426788355,[]⟩,⟨1768189500,66360172451471028,2,19420044433001122,[4673960721861585]⟩,⟨196465500,16428143343870959,1,12991278662336052,[]⟩,⟨117879300,45449166301477380,1,44249194377307139,[]⟩,⟨39293100,74433074161258380,0,44378411295948795,[]⟩,⟨1768189500,77603853195293439,0,47068189225007137,[29579095905790440]⟩,⟨1768189500,97184566428768078,1,19234883298414992,[31028939188316719]⟩,⟨353637900,39003687084672840,1,41851918271647594,[]⟩,⟨117879300,17451951755009020,0,47379837715433310,[]⟩,⟨392931000,14767784059037418,3,41551691859968147,[16551206160486272]⟩,⟨130977000,68174034072463348,0,27017941684864437,[]⟩,⟨1746360,27660711741878250,0,16336425293535149,[]⟩,⟨83160,76127997632321249,0,5987639740619250,[]⟩,⟨3960,42877225028137501,1,17262544547469374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_16_0 : Correct (atWord R23_16 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_16_1 : Correct (atWord R23_16 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_16_2 : Correct (atWord R23_16 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_16_3 : Correct (atWord R23_16 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_16_4 : Correct (atWord R23_16 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_16_5 : Correct (atWord R23_16 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_16_6 : Correct (atWord R23_16 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_7 : Correct (atWord R23_16 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_8 : Correct (atWord R23_16 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_16_9 : Correct (atWord R23_16 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_16_10 : Correct (atWord R23_16 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_11 : Correct (atWord R23_16 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_12 : Correct (atWord R23_16 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_16_13 : Correct (atWord R23_16 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_16_14 : Correct (atWord R23_16 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_16_15 : Correct (atWord R23_16 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_16 : Correct (atWord R23_16 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_16_17 : Correct (atWord R23_16 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_16_18 : Correct (atWord R23_16 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_19 : Correct (atWord R23_16 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_20 : Correct (atWord R23_16 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_21 : Correct (atWord R23_16 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_22 : Correct (atWord R23_16 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_16_23 : Correct (atWord R23_16 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_16 : wt ((2^491384345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 491384345 (R23_16.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_16_0 (.step W23_16_1 (.step W23_16_2 (.step W23_16_3 (.step W23_16_4 (.step W23_16_5 (.step W23_16_6 (.step W23_16_7 (.step W23_16_8 (.step W23_16_9 (.step W23_16_10 (.step W23_16_11 (.step W23_16_12 (.step W23_16_13 (.step W23_16_14 (.step W23_16_15 (.step W23_16_16 (.step W23_16_17 (.step W23_16_18 (.step W23_16_19 (.step W23_16_20 (.step W23_16_21 (.step W23_16_22 (.step W23_16_23 (.nil _)))))))))))))))))))))))))
private def R23_27 : RowInfo := ⟨49308808782358125,828182345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,25517228261124158,5,2736549505202467,[7491870223777500,8881584767653125,9150261142522500]⟩,⟨3536379000,58485641353535419,11,30501450559241597,[21202609074053329,49003106132226454,43700732788637704]⟩,⟨707275800,77358549938366311,0,31243805537388904,[25015096048023904,45634278652367029]⟩,⟨235758600,942393443843170,1,8521513873088415,[]⟩,⟨1178793000,82525887871257709,13,19353344681008622,[36844442923012835,35007383078434085,34993212385682210]⟩,⟨196465500,5933834852988439,0,7750322376704172,[]⟩,⟨353637900,20859535772151470,0,28227001903256209,[]⟩,⟨353637900,60422890952019421,1,23309678534353355,[]⟩,⟨1768189500,89840557585927278,11,31160237000229247,[9370037748752835,37863254048432835,11803822149417210]⟩,⟨196465500,63388913612783458,1,36471663796792302,[]⟩,⟨117879300,12576627113238631,1,27812924783187764,[]⟩,⟨39293100,79129151188149631,0,46726449809394420,[]⟩,⟨1768189500,77603853195293438,5,47068189225007137,[17838903338562315,24186026079291690,7355871862495440]⟩,⟨1768189500,59615950213638078,13,450575190849992,[31028939188316719,32146747180331719,26348431016244844]⟩,⟨353637900,67180149246020340,0,6631340569963219,[]⟩,⟨117879300,87893107158377771,0,33291606634759560,[]⟩,⟨392931000,28856015139711168,1,48595807400305022,[]⟩,⟨130977000,39997571911115848,1,12929710604190687,[]⟩,⟨1746360,27660711741878250,0,16336425293535149,[]⟩,⟨83160,76127997632321249,0,5987639740619250,[]⟩,⟨3960,42877225028137501,1,17262544547469374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_27_0 : Correct (atWord R23_27 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_27_1 : Correct (atWord R23_27 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_27_2 : Correct (atWord R23_27 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W23_27_3 : Correct (atWord R23_27 3) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_27_4 : Correct (atWord R23_27 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_27_5 : Correct (atWord R23_27 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_27_6 : Correct (atWord R23_27 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_7 : Correct (atWord R23_27 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_8 : Correct (atWord R23_27 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_27_9 : Correct (atWord R23_27 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_27_10 : Correct (atWord R23_27 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_11 : Correct (atWord R23_27 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_12 : Correct (atWord R23_27 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_27_13 : Correct (atWord R23_27 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_27_14 : Correct (atWord R23_27 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_27_15 : Correct (atWord R23_27 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_16 : Correct (atWord R23_27 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_17 : Correct (atWord R23_27 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_18 : Correct (atWord R23_27 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_19 : Correct (atWord R23_27 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_20 : Correct (atWord R23_27 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_21 : Correct (atWord R23_27 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_22 : Correct (atWord R23_27 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_27_23 : Correct (atWord R23_27 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_27 : wt ((2^828182345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 828182345 (R23_27.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_27_0 (.step W23_27_1 (.step W23_27_2 (.step W23_27_3 (.step W23_27_4 (.step W23_27_5 (.step W23_27_6 (.step W23_27_7 (.step W23_27_8 (.step W23_27_9 (.step W23_27_10 (.step W23_27_11 (.step W23_27_12 (.step W23_27_13 (.step W23_27_14 (.step W23_27_15 (.step W23_27_16 (.step W23_27_17 (.step W23_27_18 (.step W23_27_19 (.step W23_27_20 (.step W23_27_21 (.step W23_27_22 (.step W23_27_23 (.nil _)))))))))))))))))))))))))
private def R23_31 : RowInfo := ⟨49308808782358125,950654345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,29452280947689158,5,8991798351298717,[7491870223777500,8881584767653125,9150261142522500]⟩,⟨3536379000,30810341562646669,8,10232216909576597,[16432285770057079,2886887265383329,28517369120665204]⟩,⟨707275800,3613435203825060,1,9378276929966404,[16625266735158904]⟩,⟨235758600,39717511661929420,1,34340656736352165,[]⟩,⟨1178793000,8279610766257709,9,3668818642577372,[46125227561137835,6923728763467835,28654436477842835]⟩,⟨196465500,24996566499697188,1,30144855708499797,[]⟩,⟨353637900,33295787187238971,1,17294237599544959,[]⟩,⟨353637900,70186276391326920,1,45342261265262105,[]⟩,⟨1768189500,95650328769393529,0,36208983843369247,[36609140661649710,47645201057016585,46699572388767210]⟩,⟨196465500,34859781635187209,1,15775514053773552,[]⟩,⟨117879300,622976499333630,0,21836099476235264,[]⟩,⟨39293100,57449238273489630,0,40174215854878170,[]⟩,⟨1768189500,5102363602260939,12,4385860674270262,[14349328314627315,7527017653857315,28673834176268565]⟩,⟨1768189500,44785256361914329,4,8042257024836242,[11929084403055469,15190753646477344,15824021236611094]⟩,⟨353637900,42344769554397840,0,645234478372594,[]⟩,⟨117879300,77257327963086520,0,103520768824560,[]⟩,⟨392931000,26572942118732418,0,11008629615898772,[]⟩,⟨130977000,78475705020782098,1,15017887147768812,[]⟩,⟨1746360,86519447916867001,1,13607874609926399,[]⟩,⟨83160,37538495106997499,0,38145558511722375,[]⟩,⟨3960,60028115039392500,0,19406405798876249,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_31_0 : Correct (atWord R23_31 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_31_1 : Correct (atWord R23_31 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_31_2 : Correct (atWord R23_31 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_31_3 : Correct (atWord R23_31 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_31_4 : Correct (atWord R23_31 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_31_5 : Correct (atWord R23_31 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_31_6 : Correct (atWord R23_31 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_7 : Correct (atWord R23_31 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_8 : Correct (atWord R23_31 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_31_9 : Correct (atWord R23_31 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_31_10 : Correct (atWord R23_31 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_11 : Correct (atWord R23_31 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_12 : Correct (atWord R23_31 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_31_13 : Correct (atWord R23_31 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_31_14 : Correct (atWord R23_31 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_31_15 : Correct (atWord R23_31 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_16 : Correct (atWord R23_31 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_17 : Correct (atWord R23_31 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_18 : Correct (atWord R23_31 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_19 : Correct (atWord R23_31 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_20 : Correct (atWord R23_31 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_21 : Correct (atWord R23_31 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_22 : Correct (atWord R23_31 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_31_23 : Correct (atWord R23_31 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_31 : wt ((2^950654345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 950654345 (R23_31.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_31_0 (.step W23_31_1 (.step W23_31_2 (.step W23_31_3 (.step W23_31_4 (.step W23_31_5 (.step W23_31_6 (.step W23_31_7 (.step W23_31_8 (.step W23_31_9 (.step W23_31_10 (.step W23_31_11 (.step W23_31_12 (.step W23_31_13 (.step W23_31_14 (.step W23_31_15 (.step W23_31_16 (.step W23_31_17 (.step W23_31_18 (.step W23_31_19 (.step W23_31_20 (.step W23_31_21 (.step W23_31_22 (.step W23_31_23 (.nil _)))))))))))))))))))))))))
private def R24_11 : RowInfo := ⟨147926426347074375,338294345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,211299975147110362,3,138505147976333092,[106109487788493750]⟩,⟨10609137000,124399782793392284,3,30271073739395458,[22328897244450806]⟩,⟨10609137000,14125019301981650,3,114317256766557798,[29813229029447392]⟩,⟨424365480,80451292185093040,2,49926721313837975,[48551578287507700]⟩,⟨1178793000,53333403105983502,1,63999990481918202,[2927503261160270]⟩,⟨3536379000,20775181855109905,2,81744083447027718,[97003283934386751]⟩,⟨757795500,96280209011087350,3,140291092288886503,[145740725009201202]⟩,⟨212182740,124043508754754361,1,95994467836013650,[]⟩,⟨5304568500,85345419206741822,3,74028661144168332,[115369999998157180]⟩,⟨5304568500,279293839497774815,2,34276698942210848,[244288187372161]⟩,⟨1768189500,21088394689350301,1,70119474139104818,[119135504262093032]⟩,⟨70727580,161784891171882391,1,79644765659547075,[]⟩,⟨5304568500,86170688409791902,3,17404036215724852,[16567052431157445]⟩,⟨757795500,29259662559420254,2,136022329908144568,[40689667276539701]⟩,⟨5304568500,115045265501657000,2,141948587645061528,[111729276999855127]⟩,⟨212182740,219416227223572450,0,125254483247732375,[]⟩,⟨3536379000,39360908583767413,0,58799573686637642,[64183811682849350]⟩,⟨1178793000,84284599032486485,0,25291601073827658,[108871127980724331]⟩,⟨392931000,272696330271492451,2,110639316264576848,[120290124333145742]⟩,⟨5239080,194180995109540248,0,90985130564388300,[]⟩,⟨249480,251422463270632501,0,38192563117335374,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_11_0 : Correct (atWord R24_11 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_11_1 : Correct (atWord R24_11 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_2 : Correct (atWord R24_11 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_3 : Correct (atWord R24_11 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_4 : Correct (atWord R24_11 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_5 : Correct (atWord R24_11 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_6 : Correct (atWord R24_11 6) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_7 : Correct (atWord R24_11 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_11_8 : Correct (atWord R24_11 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_11_9 : Correct (atWord R24_11 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_10 : Correct (atWord R24_11 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_11 : Correct (atWord R24_11 11) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_11_12 : Correct (atWord R24_11 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_11_13 : Correct (atWord R24_11 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_14 : Correct (atWord R24_11 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_15 : Correct (atWord R24_11 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_11_16 : Correct (atWord R24_11 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W24_11_17 : Correct (atWord R24_11 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_18 : Correct (atWord R24_11 18) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W24_11_19 : Correct (atWord R24_11 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_11_20 : Correct (atWord R24_11 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_11_21 : Correct (atWord R24_11 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_11_22 : Correct (atWord R24_11 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_11_23 : Correct (atWord R24_11 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_11_24 : Correct (atWord R24_11 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_11 : wt ((2^338294345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 338294345 (R24_11.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_11_0 (.step W24_11_1 (.step W24_11_2 (.step W24_11_3 (.step W24_11_4 (.step W24_11_5 (.step W24_11_6 (.step W24_11_7 (.step W24_11_8 (.step W24_11_9 (.step W24_11_10 (.step W24_11_11 (.step W24_11_12 (.step W24_11_13 (.step W24_11_14 (.step W24_11_15 (.step W24_11_16 (.step W24_11_17 (.step W24_11_18 (.step W24_11_19 (.step W24_11_20 (.step W24_11_21 (.step W24_11_22 (.step W24_11_23 (.step W24_11_24 (.nil _))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G2322 (r : ℕ) (hr : r ∈ ([522002345, 583238345, 613856345, 858800345, 889418345, 1134362345, 6125096345, 6155714345, 6400658345, 6614984345, 6645602345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_17
  · exact c22_19
  · exact c22_20
  · exact c22_28
  · exact c22_29
  · exact c22_37
  · exact c22_200
  · exact c22_201
  · exact c22_209
  · exact c22_216
  · exact c22_217

set_option maxRecDepth 8192 in
theorem finite_G2323 (r : ℕ) (hr : r ∈ ([491384345, 828182345, 950654345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact c23_16
  · exact c23_27
  · exact c23_31

set_option maxRecDepth 8192 in
theorem finite_G2324 (r : ℕ) (hr : r ∈ ([338294345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact c24_11

end PascalCertified23
