import PascalCertCommon

namespace PascalCertified10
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
private def R24_46 : RowInfo := ⟨147926426347074375,1409924345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,271458021171436613,3,97836749692069342,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500]⟩,⟨10609137000,131156194009947285,37,40080863101893583,[93141284033344556,44263526195892056,67695908038933931,9716018399008931,44690025425923931]⟩,⟨10609137000,144835590145334151,35,25314532086939048,[16040544626469892,65869861098872392,74649373029409267,118405149215591767,95123742650141767]⟩,⟨424365480,163866984512560541,2,40181897443806725,[9907778904079850]⟩,⟨1178793000,251738017099819753,5,98886459936630077,[107613157513383827,112598303113323827,53391065516529452]⟩,⟨3536379000,33638349363551154,0,120333585972351468,[22552829567348001,30656508229451751,103815768542361126,129390120398869251,98730803668601751]⟩,⟨757795500,85106144306784851,1,141135643690955878,[]⟩,⟨212182740,99226690632408110,0,51428140003737400,[]⟩,⟨5304568500,213327439366485573,9,35114331156510207,[40789614646184680,110325731486883430,100807943355789055,101537609855335930,1040049787314055]⟩,⟨5304568500,26708004786564815,21,43047040425238973,[92105494535533411,67575515594675911,36446439315007786,85835921097905911,65938344484100911]⟩,⟨1768189500,12123156728921550,25,65636855158890443,[76453175711356157,143172086449746782,63161592112669907,53332856821563032,22913786015599907]⟩,⟨70727580,36661352680681140,1,94262001464593950,[]⟩,⟨5304568500,245336144953635652,24,103418348241867352,[44047455744645570,81236458381881195,123783417818799945,29865556959216195,66405635498754945]⟩,⟨757795500,7561188075484004,0,118741508911955818,[]⟩,⟨5304568500,87889689650503251,46,76918129685719653,[19413312204425752,113732811259972627,63259148252822002,23785008401418877,127175795733641377]⟩,⟨212182740,68176560760687450,1,133245238821158000,[]⟩,⟨3536379000,106015503854781162,33,124284790093247642,[110764069781598725,5568810758197475,131019325611363725,41894061996269975,144770168701970600]⟩,⟨1178793000,183681802506805235,12,81421786565207658,[142631440114551408,28487174812650783,46857958983799533]⟩,⟨392931000,71563165594047450,1,125841241501825598,[]⟩,⟨5239080,136881430753756498,1,107356434666040800,[]⟩,⟨249480,187106625728426250,0,141097903184865374,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_46_0 : Correct (atWord R24_46 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_46_1 : Correct (atWord R24_46 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_46_2 : Correct (atWord R24_46 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_46_3 : Correct (atWord R24_46 3) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_46_4 : Correct (atWord R24_46 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))





private theorem W24_46_5 : Correct (atWord R24_46 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_46_6 : Correct (atWord R24_46 6) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_46_7 : Correct (atWord R24_46 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_8 : Correct (atWord R24_46 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_46_9 : Correct (atWord R24_46 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_46_10 : Correct (atWord R24_46 10) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_46_11 : Correct (atWord R24_46 11) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_46_12 : Correct (atWord R24_46 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_46_13 : Correct (atWord R24_46 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_46_14 : Correct (atWord R24_46 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_46_15 : Correct (atWord R24_46 15) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_46_16 : Correct (atWord R24_46 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_46_17 : Correct (atWord R24_46 17) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_46_18 : Correct (atWord R24_46 18) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_46_19 : Correct (atWord R24_46 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_20 : Correct (atWord R24_46 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_21 : Correct (atWord R24_46 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_22 : Correct (atWord R24_46 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_23 : Correct (atWord R24_46 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_46_24 : Correct (atWord R24_46 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_46 : wt ((2^1409924345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 1409924345 (R24_46.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_46_0 (.step W24_46_1 (.step W24_46_2 (.step W24_46_3 (.step W24_46_4 (.step W24_46_5 (.step W24_46_6 (.step W24_46_7 (.step W24_46_8 (.step W24_46_9 (.step W24_46_10 (.step W24_46_11 (.step W24_46_12 (.step W24_46_13 (.step W24_46_14 (.step W24_46_15 (.step W24_46_16 (.step W24_46_17 (.step W24_46_18 (.step W24_46_19 (.step W24_46_20 (.step W24_46_21 (.step W24_46_22 (.step W24_46_23 (.step W24_46_24 (.nil _))))))))))))))))))))))))))
private def R24_439 : RowInfo := ⟨147926426347074375,13442798345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,143550247288797862,3241766191,130356619064059342,[59786486684657467,96222501771144967,145706981816158717,5526279604828717,124705763468034967,139651832916358717,10528290661371217,133107282662228092,123871663978074967,33227521790946217,39216457915759342,34936599613678717,101715659800487467,80521295456601217,56562593961761842,104883856559089342,78638330340694342,86805492311175592,54763645288584967,62837746203231217,51516113017256842,45906411589521217,124824984176516842,91533185190459967,85115676158370592,94792024322119342,81330080354160592,64366742138181217,36310830297741217,354148148867467,41765353855583092]⟩,⟨10609137000,209226154385854785,3391311454,46957924518744208,[38937291313908583,76000536805158583,100414236861927958,13291997302696708,36554861915287333,24308467922727958,123787498012040458,99807497452002958,42897698545190458,60959720288079208,65656368483796708,120091508130582958,128789801686533583,147839844802490458,32230422382522333,7131974397410458,40680087745012333,110764584715398583,53263014454387333,114342115254082333,8743693076482333,131672502874775458,53030568024024208,34185863518295458,87291988206911083,95608365249112333,130502352950583583,50148953835342958,127727882054112958,25778003119857958,11220794610387958]⟩,⟨10609137000,191332321182340401,3838796168,125741902656089673,[118934683640397798,117271788994719048,142428985366512798,7327720692292173,128147830404702798,63651191548664673,31095788230507173,131479196943828423,34142140539727173,116549401954735923,124386511609719048,75156565916026548,51400328241262173,42006479113707798,147432135402772173,101855120140023423,51652216534402173,52684668112045923,102038259540217173,71121480567370923,67288386537592173,62623082964442173,14112363409878423,136973929644772173,106177439618375298,110109958431331548,3429001506275298,83976701402469048,81820648449273423,146694643499499048,75297764884342173]⟩,⟨424365480,92033711413473040,1,87875849699131100,[]⟩,⟨1178793000,56117638497421003,5,46097356914975077,[31854112512369452,10194125416252577]⟩,⟨3536379000,86928614755664904,4,5483876075554593,[25345979008266468,71507288239941468]⟩,⟨757795500,173533460338839850,0,69580794131012128,[]⟩,⟨212182740,264164795221165610,1,121034024789674900,[]⟩,⟨5304568500,231759077657801823,3265,37898566547947707,[16678136156335930,104590206580522180,86803239336858430,83857715119707805,14599276143614680,100662121215575305,133068368335807180,131405550936322180,82371508791115930,2137230849282805,21067275086645305]⟩,⟨5304568500,45418066617024815,1402,58833655094689598,[132560434773120286,138350779245017161,71388593477548411,55543440039065911,72397770592235911,6434880869389036,38500763151579661,87957591896137786,147720235907090911,127924521892145911,67485632204829661]⟩,⟨1768189500,215762133258660300,5,19529917076685443,[55083551944507943,46269035830622318]⟩,⟨70727580,144411262329312390,0,96684286255144575,[]⟩,⟨5304568500,31395497475578152,64,112216532078809852,[9717833368221195,57013610476374945,87616200084026820,21262269599674320,119361792643896195,101108710026188070,119570433678799320,48745138164900570,105002036273623695,1509538603551195,24499939206294945]⟩,⟨757795500,261539140482412754,0,27056637471918943,[]⟩,⟨5304568500,203045665440358250,3074,70180280038440903,[67385687998893877,93714158795537002,29458530600770752,33167881670563252,139315062040308877,116135114678604502,65182180833033877,38659639953714502,94190058695754502,105891194239970752,36770756144402002]⟩,⟨212182740,164566790012253701,0,78535013379411125,[]⟩,⟨3536379000,247677400571121162,0,53620895858563892,[102446655257127017,45882408225561392]⟩,⟨1178793000,254178642618002734,3,901699044835158,[33628624539773283,87624334526783283]⟩,⟨392931000,57196510974229950,0,105794746683475598,[]⟩,⟨5239080,10588513398151499,1,37778392234017675,[]⟩,⟨249480,71338118152455001,1,89645233151100374,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_439_0 : Correct (atWord R24_439 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

































private theorem W24_439_1 : Correct (atWord R24_439 1) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

































private theorem W24_439_2 : Correct (atWord R24_439 2) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

































private theorem W24_439_3 : Correct (atWord R24_439 3) := valid_of_gate _ 32 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_4 : Correct (atWord R24_439 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_439_5 : Correct (atWord R24_439 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_439_6 : Correct (atWord R24_439 6) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_7 : Correct (atWord R24_439 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_8 : Correct (atWord R24_439 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_439_9 : Correct (atWord R24_439 9) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W24_439_10 : Correct (atWord R24_439 10) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_439_11 : Correct (atWord R24_439 11) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_12 : Correct (atWord R24_439 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_439_13 : Correct (atWord R24_439 13) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_14 : Correct (atWord R24_439 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W24_439_15 : Correct (atWord R24_439 15) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_16 : Correct (atWord R24_439 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W24_439_17 : Correct (atWord R24_439 17) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_439_18 : Correct (atWord R24_439 18) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_439_19 : Correct (atWord R24_439 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_20 : Correct (atWord R24_439 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_21 : Correct (atWord R24_439 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_22 : Correct (atWord R24_439 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_23 : Correct (atWord R24_439 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_439_24 : Correct (atWord R24_439 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_439 : wt ((2^13442798345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 13442798345 (R24_439.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_439_0 (.step W24_439_1 (.step W24_439_2 (.step W24_439_3 (.step W24_439_4 (.step W24_439_5 (.step W24_439_6 (.step W24_439_7 (.step W24_439_8 (.step W24_439_9 (.step W24_439_10 (.step W24_439_11 (.step W24_439_12 (.step W24_439_13 (.step W24_439_14 (.step W24_439_15 (.step W24_439_16 (.step W24_439_17 (.step W24_439_18 (.step W24_439_19 (.step W24_439_20 (.step W24_439_21 (.step W24_439_22 (.step W24_439_23 (.step W24_439_24 (.nil _))))))))))))))))))))))))))
private def R24_545 : RowInfo := ⟨147926426347074375,16688306345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,132060635906799113,510045,47432808322412467,[119888848001154967,741789414114967,139962176125159342,1312803379119967,132130391178534967,146770194733800592,44904316960986217,108373991601624967,34516269482207467,74035131844781842,33777918117818092,3465458905796842,20323178524131217,4335334362233092,108702042058748092,126396715350263092,15315536754767467,29608016586411217]⟩,⟨10609137000,188158773257311034,60757,49287401462913583,[96088363115482333,135601735751197333,89880546297656083,31853566578946708,128313979632429208,110248533671765458,135917483534069833,24345437559408583,70953510506242333,47363370793226083,60941729887629208,64536731286766708,12288112124150458,130262038697881708,86012569360456708,70714629953204833,119576037953712958,10188721592037958]⟩,⟨10609137000,282525311036556651,328903,74864641269888423,[97152682094718423,20760909542857173,40099053946546548,127040561739466548,12342199690179048,51363432687787173,125082294260799048,86420987525731548,86170219221055923,107630567917497798,66465134683180923,88595142072031548,74639412975127173,80558858500479048,6512701457482173,105799453611226548,32320342133187798,33965325496947798]⟩,⟨424365480,141426047257574291,3,86845682604299225,[39114408160259225]⟩,⟨1178793000,286540959492788503,0,96993179870452577,[]⟩,⟨3536379000,37313540080248655,1306,25697425017390843,[6877584313554876,280500108868626,50469818442418626,49399037602869876,23333709268474251,136128044287485501,58641587211662376,116675438392868001,35512926135812376,104211769209002376]⟩,⟨757795500,201802730346568601,0,38694342855332128,[]⟩,⟨212182740,146373076594083111,0,132885586772560525,[]⟩,⟨5304568500,62570373704783073,78834,75504305901630207,[48283415630735832,75253178386550832,71242582939258332,145031353719412707,106933451238903957,93286028908177707,7409400063350832,91336074426386457,136084843141978332,37076019760440207,55984381675637082,111118033384713957,122930722813308957,14372579576895207,46949520987975207,101141554760156457,53638389286271457,103106821643681457]⟩,⟨5304568500,267600050853737315,423449,79882474653957098,[122242554763495223,123828334178770223,85148383453358348,27671168146913348,103490907720045848,121164926873715848,123134749958010848,144895080009525848,146830983262813973,29077919228899598,105451092961435223,45032385545747723,14218848136408973,120406084352149598,4474893580757723,23364601890420848,115397740131895223,108401338297227098]⟩,⟨1768189500,78722067292106551,10,98936310440482943,[7695865582241693,41146042710377318,69558605071596068]⟩,⟨70727580,231112352418676140,1,62855826249178950,[]⟩,⟨5304568500,184509882435364403,265089,53710465720069852,[67651333934337352,139380319778890477,98914006710177352,59965452476082352,94333793063074852,145149843526096102,101250936742358602,48786043672806727,2362377743884852,27153448925506102,79560855983549227,31167459743954227,89152510788994852,129471880357384852,103643855792260477,86974705663874227,75023514766390477,141216752538019852]⟩,⟨757795500,94020977764256505,1,142676652493680193,[]⟩,⟨5304568500,281041379539160751,17643,83451802070959653,[25527690577270278,76918567453304028,5308392196429653,68101255036320903,103121795546220903,46197672714765903,45269373211694028,93202497194132778,29700340062340278,124633517788911528,107819826518230278,76566349401239028,73758174261152778,126918442104280278,123361646277066528,120649046362350903,100842672628274028,145881075976082778]⟩,⟨212182740,122190727354574950,1,140957570855439875,[]⟩,⟨3536379000,259538243338644913,1215,104572403521870142,[20165050144222475,27063107980094975,87278987611880600,34905631163761850,121243379644323725,145519237699274975,53729956427255600,110144800320616850,47557514225285600,42436543514598725]⟩,⟨1178793000,127050454644966485,1,40242945125847033,[]⟩,⟨392931000,259164946269106201,0,129599959280266223,[]⟩,⟨5239080,150913977126601498,1,82214789081360175,[]⟩,⟨249480,212832960745308750,0,70350481888438499,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_545_0 : Correct (atWord R24_545 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_545_1 : Correct (atWord R24_545 1) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




















private theorem W24_545_2 : Correct (atWord R24_545 2) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




















private theorem W24_545_3 : Correct (atWord R24_545 3) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_545_4 : Correct (atWord R24_545 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_5 : Correct (atWord R24_545 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_545_6 : Correct (atWord R24_545 6) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_7 : Correct (atWord R24_545 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_8 : Correct (atWord R24_545 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_545_9 : Correct (atWord R24_545 9) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




















private theorem W24_545_10 : Correct (atWord R24_545 10) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W24_545_11 : Correct (atWord R24_545 11) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_12 : Correct (atWord R24_545 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_545_13 : Correct (atWord R24_545 13) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_14 : Correct (atWord R24_545 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




















private theorem W24_545_15 : Correct (atWord R24_545 15) := valid_of_gate _ 19 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_16 : Correct (atWord R24_545 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_545_17 : Correct (atWord R24_545 17) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_545_18 : Correct (atWord R24_545 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_19 : Correct (atWord R24_545 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_20 : Correct (atWord R24_545 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_21 : Correct (atWord R24_545 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_22 : Correct (atWord R24_545 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_23 : Correct (atWord R24_545 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_545_24 : Correct (atWord R24_545 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_545 : wt ((2^16688306345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 16688306345 (R24_545.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_545_0 (.step W24_545_1 (.step W24_545_2 (.step W24_545_3 (.step W24_545_4 (.step W24_545_5 (.step W24_545_6 (.step W24_545_7 (.step W24_545_8 (.step W24_545_9 (.step W24_545_10 (.step W24_545_11 (.step W24_545_12 (.step W24_545_13 (.step W24_545_14 (.step W24_545_15 (.step W24_545_16 (.step W24_545_17 (.step W24_545_18 (.step W24_545_19 (.step W24_545_20 (.step W24_545_21 (.step W24_545_22 (.step W24_545_23 (.step W24_545_24 (.nil _))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G1024 (r : ℕ) (hr : r ∈ ([1409924345, 13442798345, 16688306345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact c24_46
  · exact c24_439
  · exact c24_545

end PascalCertified10
