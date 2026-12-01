import PascalCertCommon

namespace PascalCertified18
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
private def R22_69 : RowInfo := ⟨2143861251406875,2114138345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2519443927850453,476,1956963595599967,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250]⟩,⟨3536379000,1263243828684113,355,78677682405268,[872100466564601,1362063702015851,1970570605553351,875969781388976,276062096577101,1187767717185851,446874512286476,808818686567726]⟩,⟨130977000,1854781147085569,1,621899301801050,[]⟩,⟨1178793000,819318425594416,1,1739168385645912,[]⟩,⟨196465500,2712861579221154,0,120588332034311,[]⟩,⟨196465500,2080537963250077,1,73752379225911,[]⟩,⟨1768189500,4264498195453187,37,809979113533126,[293145947542501,1127167201845001,1530983234870626,319404699436876,1793612864227501]⟩,⟨1768189500,3781770698707013,0,200958777950899,[850340974222774,2045420596779649,1390413607639024,1123041855800899,739094425629649]⟩,⟨589396500,361233980527836,0,694860660437150,[]⟩,⟨589396500,1173329320170851,1,1670203634448999,[]⟩,⟨196465500,2918713270083625,0,1800739018064492,[]⟩,⟨196465500,1456207582334358,1,393361673137641,[]⟩,⟨353637900,108599707498108,1,956235884459614,[]⟩,⟨1768189500,2756614648806454,34,438945089694022,[1818335935906522,1739660813446522,1086474920767147,800613479530897,504130956635272]⟩,⟨589396500,4261304847766122,1,1670896738184828,[]⟩,⟨196465500,3506433465061204,0,278395965402048,[]⟩,⟨130977000,2702418348726451,0,929090876577578,[]⟩,⟨1746360,3951501656791498,1,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_69_0 : Correct (atWord R22_69 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_69_1 : Correct (atWord R22_69 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_69_2 : Correct (atWord R22_69 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_69_3 : Correct (atWord R22_69 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_4 : Correct (atWord R22_69 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_5 : Correct (atWord R22_69 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_6 : Correct (atWord R22_69 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_69_7 : Correct (atWord R22_69 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_69_8 : Correct (atWord R22_69 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_69_9 : Correct (atWord R22_69 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_10 : Correct (atWord R22_69 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_11 : Correct (atWord R22_69 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_12 : Correct (atWord R22_69 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_13 : Correct (atWord R22_69 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_69_14 : Correct (atWord R22_69 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_69_15 : Correct (atWord R22_69 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_16 : Correct (atWord R22_69 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_17 : Correct (atWord R22_69 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_18 : Correct (atWord R22_69 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_19 : Correct (atWord R22_69 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_20 : Correct (atWord R22_69 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_21 : Correct (atWord R22_69 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_69_22 : Correct (atWord R22_69 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_69 : wt ((2^2114138345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2114138345 (R22_69.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_69_0 (.step W22_69_1 (.step W22_69_2 (.step W22_69_3 (.step W22_69_4 (.step W22_69_5 (.step W22_69_6 (.step W22_69_7 (.step W22_69_8 (.step W22_69_9 (.step W22_69_10 (.step W22_69_11 (.step W22_69_12 (.step W22_69_13 (.step W22_69_14 (.step W22_69_15 (.step W22_69_16 (.step W22_69_17 (.step W22_69_18 (.step W22_69_19 (.step W22_69_20 (.step W22_69_21 (.step W22_69_22 (.nil _))))))))))))))))))))))))
private def R22_71 : RowInfo := ⟨2143861251406875,2175374345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,199247768319202,476,796865515834342,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250]⟩,⟨3536379000,2840977217165362,74,867544376645893,[630800065973351,814497408366476,810472525787726,634669380797726,1872357054334601,27669637420226,205574111695226,261252392918351]⟩,⟨130977000,1836219577809319,0,612618517162925,[]⟩,⟨1178793000,503771747898166,1,1581395046797787,[]⟩,⟨196465500,1524921145541154,1,1670479366601186,[]⟩,⟨196465500,484243005492577,0,1419466151754036,[]⟩,⟨1768189500,1090469849214437,22,1366826191820626,[237461239713751,1990280173190626,2087830313158126,263719991608126,512864584166251]⟩,⟨1768189500,3150677343314513,29,2029273351661524,[1453591975700899,198544453792774,1074866929942774,1726292857279024,1036079534049649]⟩,⟨589396500,101372010660336,0,564929675503400,[]⟩,⟨589396500,486551256949601,0,1326814602838374,[]⟩,⟨196465500,3271383086332375,1,1977073926188867,[]⟩,⟨196465500,2662709585290609,1,996612674615766,[]⟩,⟨353637900,3264066484460608,1,390108021533989,[]⟩,⟨1768189500,2589560525320205,58,355418027950897,[2041074767221522,431070179470897,1002947859024022,1023352310845897,1339401574066522]⟩,⟨589396500,1031591793698623,0,56040211151078,[]⟩,⟨196465500,2170000477171204,1,1754040722863923,[]⟩,⟨130977000,29552372946450,1,1736519140094453,[]⟩,⟨1746360,833158018381499,1,1211791117794300,[]⟩,⟨83160,3112963118133751,0,118604856872249,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_71_0 : Correct (atWord R22_71 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_71_1 : Correct (atWord R22_71 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_71_2 : Correct (atWord R22_71 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_71_3 : Correct (atWord R22_71 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_4 : Correct (atWord R22_71 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_5 : Correct (atWord R22_71 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_6 : Correct (atWord R22_71 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_71_7 : Correct (atWord R22_71 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_71_8 : Correct (atWord R22_71 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_71_9 : Correct (atWord R22_71 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_10 : Correct (atWord R22_71 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_11 : Correct (atWord R22_71 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_12 : Correct (atWord R22_71 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_13 : Correct (atWord R22_71 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_71_14 : Correct (atWord R22_71 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_71_15 : Correct (atWord R22_71 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_16 : Correct (atWord R22_71 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_17 : Correct (atWord R22_71 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_18 : Correct (atWord R22_71 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_19 : Correct (atWord R22_71 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_20 : Correct (atWord R22_71 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_21 : Correct (atWord R22_71 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_71_22 : Correct (atWord R22_71 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_71 : wt ((2^2175374345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2175374345 (R22_71.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_71_0 (.step W22_71_1 (.step W22_71_2 (.step W22_71_3 (.step W22_71_4 (.step W22_71_5 (.step W22_71_6 (.step W22_71_7 (.step W22_71_8 (.step W22_71_9 (.step W22_71_10 (.step W22_71_11 (.step W22_71_12 (.step W22_71_13 (.step W22_71_14 (.step W22_71_15 (.step W22_71_16 (.step W22_71_17 (.step W22_71_18 (.step W22_71_19 (.step W22_71_20 (.step W22_71_21 (.step W22_71_22 (.nil _))))))))))))))))))))))))
private def R22_101 : RowInfo := ⟨2143861251406875,3093914345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3985807900674203,6620,546284330604967,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125]⟩,⟨3536379000,780643027501612,646,1981238533220893,[1299016559918351,1176448009253351,559891340558351,1302885874742726,90446403814601,1920949703597726,873790605640226,623202993805226,768664245523976,1900668931238351,1103091072475226,972850792463351]⟩,⟨130977000,1557796038665569,1,473406747591050,[]⟩,⟨1178793000,58294085268167,4,1358656215482787,[1411345452360909,1583980019912784]⟩,⟨196465500,856704651596154,0,1336371119628686,[]⟩,⟨196465500,2266153656012576,1,166560225607161,[]⟩,⟨1768189500,644992186584436,1,1144087360505626,[1546051873689376]⟩,⟨1768189500,2259722018054513,0,1583795689031524,[1926911992245274]⟩,⟨589396500,491164965461586,1,759826152904025,[583782782454650]⟩,⟨589396500,3048047817072101,3,463701631492749,[635961986098374]⟩,⟨196465500,4273707827249875,0,334375045240742,[]⟩,⟨196465500,3609349618379358,0,1469932691160141,[]⟩,⟨353637900,3431120607946859,0,473635083277114,[919826213315304]⟩,⟨1768189500,83748673026455,2,1246373353210897,[1094434734132772]⟩,⟨589396500,4038566016451123,1,1559527322527328,[128900526185453]⟩,⟨196465500,3562118172889954,0,306238319316423,[]⟩,⟨130977000,2813787764383950,1,984775584406328,[]⟩,⟨1746360,1222950973182748,1,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_101_0 : Correct (atWord R22_101 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W22_101_1 : Correct (atWord R22_101 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W22_101_2 : Correct (atWord R22_101 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_101_3 : Correct (atWord R22_101 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_101_4 : Correct (atWord R22_101 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_101_5 : Correct (atWord R22_101 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_6 : Correct (atWord R22_101 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_101_7 : Correct (atWord R22_101 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_101_8 : Correct (atWord R22_101 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_101_9 : Correct (atWord R22_101 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_101_10 : Correct (atWord R22_101 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_101_11 : Correct (atWord R22_101 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_12 : Correct (atWord R22_101 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_101_13 : Correct (atWord R22_101 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_101_14 : Correct (atWord R22_101 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_101_15 : Correct (atWord R22_101 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_101_16 : Correct (atWord R22_101 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_17 : Correct (atWord R22_101 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_18 : Correct (atWord R22_101 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_19 : Correct (atWord R22_101 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_20 : Correct (atWord R22_101 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_21 : Correct (atWord R22_101 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_101_22 : Correct (atWord R22_101 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_101 : wt ((2^3093914345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3093914345 (R22_101.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_101_0 (.step W22_101_1 (.step W22_101_2 (.step W22_101_3 (.step W22_101_4 (.step W22_101_5 (.step W22_101_6 (.step W22_101_7 (.step W22_101_8 (.step W22_101_9 (.step W22_101_10 (.step W22_101_11 (.step W22_101_12 (.step W22_101_13 (.step W22_101_14 (.step W22_101_15 (.step W22_101_16 (.step W22_101_17 (.step W22_101_18 (.step W22_101_19 (.step W22_101_20 (.step W22_101_21 (.step W22_101_22 (.nil _))))))))))))))))))))))))
private def R22_108 : RowInfo := ⟨2143861251406875,3308240345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2296705096535453,2524,1845594179942467,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125,1192772812295625]⟩,⟨3536379000,4158848635779113,10661,1526480085952768,[454465157848976,331896607183976,1859201189895851,458334472673351,1389756253152101,1076398301528351,29239203570851,1922512843142726,2067974094861476,1056117529168976,258539670405851,128299390393976,1290631528888976]⟩,⟨130977000,3636691797605569,1,1512854627061050,[]⟩,⟨1178793000,1097741964738167,1,1878380155217787,[306932080424034,479566647975909,327399146507784]⟩,⟨196465500,986635636529905,0,1401336612095561,[]⟩,⟨196465500,966843806675076,1,1660766552345286,[]⟩,⟨1768189500,255199231783187,1,949190883105001,[]⟩,⟨1768189500,50895274180763,0,479382317094649,[]⟩,⟨589396500,3869370573739087,1,305067705635900,[]⟩,⟨589396500,2788185847204600,1,333770646558999,[]⟩,⟨196465500,3364190932713625,1,2023477849379492,[]⟩,⟨196465500,1400522874505609,0,365519319223266,[]⟩,⟨353637900,1612086818874358,1,1707979440147739,[]⟩,⟨1768189500,1642920492231454,1,2025959262813397,[]⟩,⟨589396500,1310015332842373,0,195251980722953,[]⟩,⟨196465500,3172325218088704,1,111341841915798,[]⟩,⟨130977000,2034201854781450,1,594982629605078,[]⟩,⟨1746360,3171915747188999,0,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_108_0 : Correct (atWord R22_108 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_108_1 : Correct (atWord R22_108 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_108_2 : Correct (atWord R22_108 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_108_3 : Correct (atWord R22_108 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_108_4 : Correct (atWord R22_108 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_108_5 : Correct (atWord R22_108 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_6 : Correct (atWord R22_108 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_7 : Correct (atWord R22_108 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_8 : Correct (atWord R22_108 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_9 : Correct (atWord R22_108 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_10 : Correct (atWord R22_108 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_11 : Correct (atWord R22_108 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_12 : Correct (atWord R22_108 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_13 : Correct (atWord R22_108 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_14 : Correct (atWord R22_108 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_15 : Correct (atWord R22_108 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_16 : Correct (atWord R22_108 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_17 : Correct (atWord R22_108 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_18 : Correct (atWord R22_108 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_19 : Correct (atWord R22_108 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_20 : Correct (atWord R22_108 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_21 : Correct (atWord R22_108 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_108_22 : Correct (atWord R22_108 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_108 : wt ((2^3308240345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3308240345 (R22_108.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_108_0 (.step W22_108_1 (.step W22_108_2 (.step W22_108_3 (.step W22_108_4 (.step W22_108_5 (.step W22_108_6 (.step W22_108_7 (.step W22_108_8 (.step W22_108_9 (.step W22_108_10 (.step W22_108_11 (.step W22_108_12 (.step W22_108_13 (.step W22_108_14 (.step W22_108_15 (.step W22_108_16 (.step W22_108_17 (.step W22_108_18 (.step W22_108_19 (.step W22_108_20 (.step W22_108_21 (.step W22_108_22 (.nil _))))))))))))))))))))))))
private def R22_124 : RowInfo := ⟨2143861251406875,3798128345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,886025831540453,11972,1140254547444967,[1317543464469967,1307917277040592,1483588539696217,653867669813092,1920982705641217,1860023394116842,1368156223541842,1747056894206842,1086883215681217,484913587641217,42265958233717,50130158966842,369491552162467]⟩,⟨3536379000,3917548235187862,12862,1405829885657143,[1363197946946518,1547623729957768,1708611835127143,1592885712754018,409199384149018,426665132840893,592667495630893,94780869739018,1375477736955268,924311223671518,708844855899643,1901342250504643,1388424734782768]⟩,⟨130977000,3488199243395569,1,1438608349956050,[]⟩,⟨1178793000,2861091045981916,10,616193444432787,[1102251729287787,259252163665287,944269856220912]⟩,⟨196465500,58557172717404,0,937297380189311,[]⟩,⟨196465500,1059651653056326,0,1707170475535911,[]⟩,⟨1768189500,589307478755687,1,1116245006591251,[1121319676817538]⟩,⟨1768189500,3577593436668262,3,98870146931524,[1679543147147843]⟩,⟨589396500,1790474814799086,1,1409481077572775,[1001915598041006]⟩,⟨589396500,1581683844248350,2,1874380896487749,[1749823079518293]⟩,⟨196465500,1897826959889875,0,1290295862967617,[]⟩,⟨196465500,2477093892528109,1,903804828234516,[]⟩,⟨353637900,1129486017691858,2,1466679039556489,[47432457331554]⟩,⟨1768189500,306487504341455,1,1357742768868397,[889016865510929]⟩,⟨589396500,1198645917184873,2,139567272894203,[949413596654477]⟩,⟨196465500,1056306320596204,0,1197193644576423,[]⟩,⟨130977000,2089886562610200,1,622824983519453,[]⟩,⟨1746360,3951501656791498,0,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_124_0 : Correct (atWord R22_124 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))















private theorem W22_124_1 : Correct (atWord R22_124 1) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))















private theorem W22_124_2 : Correct (atWord R22_124 2) := valid_of_gate _ 14 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_124_3 : Correct (atWord R22_124 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_124_4 : Correct (atWord R22_124 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_124_5 : Correct (atWord R22_124 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_6 : Correct (atWord R22_124 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_124_7 : Correct (atWord R22_124 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_124_8 : Correct (atWord R22_124 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_124_9 : Correct (atWord R22_124 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_124_10 : Correct (atWord R22_124 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_124_11 : Correct (atWord R22_124 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_12 : Correct (atWord R22_124 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_124_13 : Correct (atWord R22_124 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_124_14 : Correct (atWord R22_124 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_124_15 : Correct (atWord R22_124 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_124_16 : Correct (atWord R22_124 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_17 : Correct (atWord R22_124 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_18 : Correct (atWord R22_124 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_19 : Correct (atWord R22_124 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_20 : Correct (atWord R22_124 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_21 : Correct (atWord R22_124 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_124_22 : Correct (atWord R22_124 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_124 : wt ((2^3798128345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3798128345 (R22_124.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_124_0 (.step W22_124_1 (.step W22_124_2 (.step W22_124_3 (.step W22_124_4 (.step W22_124_5 (.step W22_124_6 (.step W22_124_7 (.step W22_124_8 (.step W22_124_9 (.step W22_124_10 (.step W22_124_11 (.step W22_124_12 (.step W22_124_13 (.step W22_124_14 (.step W22_124_15 (.step W22_124_16 (.step W22_124_17 (.step W22_124_18 (.step W22_124_19 (.step W22_124_20 (.step W22_124_21 (.step W22_124_22 (.nil _))))))))))))))))))))))))
private def R22_130 : RowInfo := ⟨2143861251406875,3981836345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2500882358574202,339,1947682810961842,[593642262696217,1809079647499342,147155551806217,2073827719446217,278283824693092,523590406226842,644255021768092,104358013258717,1894311479198092,1904873637274342,543428328692467,857558422483717]⟩,⟨3536379000,75303395004113,2823,1628568716972143,[54607312970893,1464096668214643,1931350666442143,284295078778393,325672322405893,649403964155893,1427938113062143,11253807995893,1598216568270268,1759581841102768,625317794156518,2124081081819643]⟩,⟨130977000,3432514535566818,1,1410765996041675,[]⟩,⟨1178793000,1914451012893167,0,142873427888412,[935197605801537,704729826295287]⟩,⟨196465500,782458374491155,0,1299247981076186,[]⟩,⟨196465500,558489282597577,1,1456589290306536,[]⟩,⟨1768189500,3930389948480687,0,642924990046876,[1789536170762538]⟩,⟨1768189500,1684313370490762,2,1296091365249649,[1512489023661593]⟩,⟨589396500,1010888905196587,3,1019688122771525,[667807351068506]⟩,⟨589396500,3809072157398351,3,844213801655874,[1360030124717043]⟩,⟨196465500,2955836408636125,0,1819300587340742,[]⟩,⟨196465500,1808877398583109,0,569696581262016,[]⟩,⟨353637900,2020441342951859,0,1912156702186489,[241746529195864]⟩,⟨1768189500,4093047636696455,0,1107161583639022,[415696848966554]⟩,⟨589396500,84951760609872,2,1726581446013578,[1617630090599477]⟩,⟨196465500,1334729859739955,1,1336405414148298,[]⟩,⟨130977000,2646733640897701,1,901248522663203,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_130_0 : Correct (atWord R22_130 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W22_130_1 : Correct (atWord R22_130 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W22_130_2 : Correct (atWord R22_130 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_130_3 : Correct (atWord R22_130 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_130_4 : Correct (atWord R22_130 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_130_5 : Correct (atWord R22_130 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_6 : Correct (atWord R22_130 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_130_7 : Correct (atWord R22_130 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_130_8 : Correct (atWord R22_130 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_130_9 : Correct (atWord R22_130 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_130_10 : Correct (atWord R22_130 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_130_11 : Correct (atWord R22_130 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_12 : Correct (atWord R22_130 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_130_13 : Correct (atWord R22_130 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_130_14 : Correct (atWord R22_130 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_130_15 : Correct (atWord R22_130 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_130_16 : Correct (atWord R22_130 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_17 : Correct (atWord R22_130 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_18 : Correct (atWord R22_130 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_19 : Correct (atWord R22_130 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_20 : Correct (atWord R22_130 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_21 : Correct (atWord R22_130 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_130_22 : Correct (atWord R22_130 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_130 : wt ((2^3981836345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3981836345 (R22_130.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_130_0 (.step W22_130_1 (.step W22_130_2 (.step W22_130_3 (.step W22_130_4 (.step W22_130_5 (.step W22_130_6 (.step W22_130_7 (.step W22_130_8 (.step W22_130_9 (.step W22_130_10 (.step W22_130_11 (.step W22_130_12 (.step W22_130_13 (.step W22_130_14 (.step W22_130_15 (.step W22_130_16 (.step W22_130_17 (.step W22_130_18 (.step W22_130_19 (.step W22_130_20 (.step W22_130_21 (.step W22_130_22 (.nil _))))))))))))))))))))))))
private def R22_179 : RowInfo := ⟨2143861251406875,5482118345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3540330238044203,7,323545499289967,[1113366202431217,184942335827467,666879491541217,449690407774342,798007764428092,1043314345961842]⟩,⟨3536379000,2284130138877862,19,589120837502143,[1159020684907768,424648788744643,891902786972143,1388708450715268,1430085694342768,1753817336092768]⟩,⟨130977000,833894836891818,1,111456146704175,[]⟩,⟨1178793000,615141163555666,12,1637079754626537,[1661926637590284,915763525967784,1069861917557784]⟩,⟨196465500,1691975269027405,0,1754006428344311,[]⟩,⟨196465500,38765342862576,1,1196727320439036,[]⟩,⟨1768189500,1201839264871936,5,1422510899649376,[1518209519775001,1433433094903126,2143515020986876,1544468271669376,2099878757285626,91675175306251]⟩,⟨1768189500,3373416174629512,59,2140642767319024,[1871227284416524,1228711548624649,1186236345600274,66914587774,2066246628881524,219624395546524]⟩,⟨589396500,3219715649070336,0,2124101494708400,[1948058124259025]⟩,⟨589396500,1990038368325851,1,2078558158526499,[1332020833957749]⟩,⟨196465500,876940649696125,1,779852707870742,[]⟩,⟨196465500,3497980202721858,0,1414247983331391,[]⟩,⟨353637900,2150372327885608,0,1977122194653364,[]⟩,⟨1768189500,2144082862690205,28,132679196635897,[1205804149790272,514597241214022,780209027709022,188081693414647,1422928635809647,1415732333626522]⟩,⟨589396500,2423709489417372,2,752099059010453,[852801727959203]⟩,⟨196465500,2893901678944954,1,2115991323750798,[]⟩,⟨130977000,1477354776493950,1,316559090461328,[]⟩,⟨1746360,3951501656791498,0,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_179_0 : Correct (atWord R22_179 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_179_1 : Correct (atWord R22_179 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_179_2 : Correct (atWord R22_179 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_179_3 : Correct (atWord R22_179 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_179_4 : Correct (atWord R22_179 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_179_5 : Correct (atWord R22_179 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_6 : Correct (atWord R22_179 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_179_7 : Correct (atWord R22_179 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_179_8 : Correct (atWord R22_179 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_179_9 : Correct (atWord R22_179 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_179_10 : Correct (atWord R22_179 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_179_11 : Correct (atWord R22_179 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_12 : Correct (atWord R22_179 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_13 : Correct (atWord R22_179 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_179_14 : Correct (atWord R22_179 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_179_15 : Correct (atWord R22_179 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_179_16 : Correct (atWord R22_179 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_17 : Correct (atWord R22_179 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_18 : Correct (atWord R22_179 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_19 : Correct (atWord R22_179 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_20 : Correct (atWord R22_179 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_21 : Correct (atWord R22_179 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_179_22 : Correct (atWord R22_179 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_179 : wt ((2^5482118345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5482118345 (R22_179.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_179_0 (.step W22_179_1 (.step W22_179_2 (.step W22_179_3 (.step W22_179_4 (.step W22_179_5 (.step W22_179_6 (.step W22_179_7 (.step W22_179_8 (.step W22_179_9 (.step W22_179_10 (.step W22_179_11 (.step W22_179_12 (.step W22_179_13 (.step W22_179_14 (.step W22_179_15 (.step W22_179_16 (.step W22_179_17 (.step W22_179_18 (.step W22_179_19 (.step W22_179_20 (.step W22_179_21 (.step W22_179_22 (.nil _))))))))))))))))))))))))
private def R22_220 : RowInfo := ⟨2143861251406875,6737456345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,997395247197952,2,1195939255273717,[454430493124342]⟩,⟨3536379000,2469745831640363,2,681928683883393,[1864360317405268]⟩,⟨130977000,2597243918135569,1,993130687326050,[]⟩,⟨1178793000,578018025003167,1,1618518185350287,[573247004914662]⟩,⟨196465500,3065531395469904,1,296923240158686,[]⟩,⟨196465500,1616498731343826,0,1985594014679661,[]⟩,⟨1768189500,2593956960590686,1,2118569747508751,[376673009285626]⟩,⟨1768189500,3299169897524512,2,2103519628766524,[302774680573399]⟩,⟨589396500,2180267769600337,0,1604377554973400,[1428334184524025]⟩,⟨589396500,2918116832138350,3,398736139025874,[570996493631499]⟩,⟨196465500,1675088128574875,1,1178926447310117,[]⟩,⟨196465500,361074995035608,1,1989656630895141,[]⟩,⟨353637900,2521603713410608,3,18876636008989,[1717391286657739]⟩,⟨1768189500,863334582628955,3,1636166308012147,[1484227688934022]⟩,⟨589396500,530429423239872,3,1949320277328578,[518693480986703]⟩,⟨196465500,1223360444082455,1,1280720706319548,[]⟩,⟨130977000,2423994809582700,1,789879107005703,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_220_0 : Correct (atWord R22_220 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_220_1 : Correct (atWord R22_220 1) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_2 : Correct (atWord R22_220 2) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_220_3 : Correct (atWord R22_220 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_220_4 : Correct (atWord R22_220 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_220_5 : Correct (atWord R22_220 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_6 : Correct (atWord R22_220 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_220_7 : Correct (atWord R22_220 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_8 : Correct (atWord R22_220 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_9 : Correct (atWord R22_220 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_10 : Correct (atWord R22_220 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_220_11 : Correct (atWord R22_220 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_12 : Correct (atWord R22_220 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_220_13 : Correct (atWord R22_220 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_14 : Correct (atWord R22_220 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_220_15 : Correct (atWord R22_220 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_220_16 : Correct (atWord R22_220 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_17 : Correct (atWord R22_220 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_18 : Correct (atWord R22_220 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_19 : Correct (atWord R22_220 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_20 : Correct (atWord R22_220 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_21 : Correct (atWord R22_220 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_220_22 : Correct (atWord R22_220 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_220 : wt ((2^6737456345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6737456345 (R22_220.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_220_0 (.step W22_220_1 (.step W22_220_2 (.step W22_220_3 (.step W22_220_4 (.step W22_220_5 (.step W22_220_6 (.step W22_220_7 (.step W22_220_8 (.step W22_220_9 (.step W22_220_10 (.step W22_220_11 (.step W22_220_12 (.step W22_220_13 (.step W22_220_14 (.step W22_220_15 (.step W22_220_16 (.step W22_220_17 (.step W22_220_18 (.step W22_220_19 (.step W22_220_20 (.step W22_220_21 (.step W22_220_22 (.nil _))))))))))))))))))))))))
private def R23_80 : RowInfo := ⟨49308808782358125,2450936345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,77656676358110409,565,11655383542440592,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875,46622351722196250]⟩,⟨3536379000,70179429997572918,238,34204483629853472,[31959038469640204,41996113730442079,39756399317434579,9374330654595829,42554742839605204,8067176012320204,39973554199485829,25382918344780204,13095564992935204]⟩,⟨707275800,8161019676506310,3,24515236674748279,[23186781474313279]⟩,⟨235758600,22696552635608171,0,8679287211936540,[]⟩,⟨1178793000,24910776837777709,0,1265095421302997,[]⟩,⟨196465500,68783308422370939,0,43462781664209172,[]⟩,⟨353637900,46288885680613971,2,32366231851859959,[40838038061939844]⟩,⟨353637900,16134986658886921,3,16172755147635230,[44593183991988235]⟩,⟨1768189500,52123448816587279,2,25164850124000497,[13152525580034872,17094893257098622,13587135564339247,8555760424552372]⟩,⟨196465500,18748339503402209,0,22726821747729177,[]⟩,⟨117879300,51425991608429881,0,47237607030783389,[]⟩,⟨39293100,87723157763053380,1,33872563085591295,[]⟩,⟨1768189500,62401927958044688,5,37323365354975887,[34443874588460887,9093927615808387,44167821933935887,7141881023364637]⟩,⟨1768189500,31402364913738078,6,14213978809189367,[32435110412417492,11374367869309367,27138208514451242,32594142190322492]⟩,⟨353637900,10381747260695340,3,16821642102624469,[17326240674234039]⟩,⟨117879300,10212939737271521,1,5170829181240810,[]⟩,⟨392931000,55417620774024919,0,16855523937917522,[]⟩,⟨130977000,40665788405060849,1,4688373845535687,[]⟩,⟨1746360,17526094917045750,0,26276145640967024,[]⟩,⟨83160,41826217609811249,0,1699917237805500,[]⟩,⟨3960,85754450056275000,0,47276602067165624,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_80_0 : Correct (atWord R23_80 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W23_80_1 : Correct (atWord R23_80 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W23_80_2 : Correct (atWord R23_80 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_80_3 : Correct (atWord R23_80 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_80_4 : Correct (atWord R23_80 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_5 : Correct (atWord R23_80 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_6 : Correct (atWord R23_80 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_80_7 : Correct (atWord R23_80 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_80_8 : Correct (atWord R23_80 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W23_80_9 : Correct (atWord R23_80 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_80_10 : Correct (atWord R23_80 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_11 : Correct (atWord R23_80 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_12 : Correct (atWord R23_80 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W23_80_13 : Correct (atWord R23_80 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W23_80_14 : Correct (atWord R23_80 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_80_15 : Correct (atWord R23_80 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_80_16 : Correct (atWord R23_80 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_17 : Correct (atWord R23_80 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_18 : Correct (atWord R23_80 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_19 : Correct (atWord R23_80 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_20 : Correct (atWord R23_80 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_21 : Correct (atWord R23_80 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_22 : Correct (atWord R23_80 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_80_23 : Correct (atWord R23_80 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_80 : wt ((2^2450936345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 2450936345 (R23_80.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_80_0 (.step W23_80_1 (.step W23_80_2 (.step W23_80_3 (.step W23_80_4 (.step W23_80_5 (.step W23_80_6 (.step W23_80_7 (.step W23_80_8 (.step W23_80_9 (.step W23_80_10 (.step W23_80_11 (.step W23_80_12 (.step W23_80_13 (.step W23_80_14 (.step W23_80_15 (.step W23_80_16 (.step W23_80_17 (.step W23_80_18 (.step W23_80_19 (.step W23_80_20 (.step W23_80_21 (.step W23_80_22 (.step W23_80_23 (.nil _)))))))))))))))))))))))))
private def R23_104 : RowInfo := ⟨49308808782358125,3185768345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,58389767449362909,6709,19172819099321842,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000,41769501282856875,46622351722196250,40928944100859375,19787139622222500,4656457207276875]⟩,⟨3536379000,58485641353535418,7817,30501450559241597,[37638878668172704,16130566943987704,10828193600398954,6478725847500829,40271669818626454,577582809353329,2776169369880829,18812122820987704,42051613063885204,31537731222028954,46261520883949579,7199499560177704]⟩,⟨707275800,11613471561888810,2,47680075131508279,[9146101533291459]⟩,⟨235758600,66687471820320671,0,41394053061327165,[]⟩,⟨1178793000,16780809494780209,3,35789614275127997,[20408173328893460,18571113484314710,18556942791562835]⟩,⟨196465500,71678913229465938,1,40622861564942922,[]⟩,⟨353637900,86604614148628971,1,11790732309136834,[9851049355164334]⟩,⟨353637900,27550351763780670,3,6873408940233980,[46763317056588980]⟩,⟨1768189500,56968018397688528,1,14723967406109872,[32419434488782372]⟩,⟨196465500,96261452801022208,1,3599124608553552,[]⟩,⟨117879300,78321705489716131,1,11376655189068389,[]⟩,⟨39293100,13384072811672131,0,13853910621155670,[]⟩,⟨1768189500,77603853195293439,1,47068189225007137,[9886918435982137]⟩,⟨1768189500,92488489401876828,1,16886844784969367,[23163606558930617]⟩,⟨353637900,67180149246020340,3,6631340569963219,[886716066886969]⟩,⟨117879300,87893107158377771,0,33291606634759560,[]⟩,⟨392931000,28856015139711168,1,48595807400305022,[]⟩,⟨130977000,39997571911115848,1,12929710604190687,[]⟩,⟨1746360,27660711741878250,0,16336425293535149,[]⟩,⟨83160,76127997632321249,0,5987639740619250,[]⟩,⟨3960,42877225028137501,1,17262544547469374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_104_0 : Correct (atWord R23_104 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W23_104_1 : Correct (atWord R23_104 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W23_104_2 : Correct (atWord R23_104 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_104_3 : Correct (atWord R23_104 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_104_4 : Correct (atWord R23_104 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_104_5 : Correct (atWord R23_104 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_104_6 : Correct (atWord R23_104 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_104_7 : Correct (atWord R23_104 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_104_8 : Correct (atWord R23_104 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_104_9 : Correct (atWord R23_104 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_104_10 : Correct (atWord R23_104 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_11 : Correct (atWord R23_104 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_12 : Correct (atWord R23_104 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_104_13 : Correct (atWord R23_104 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_104_14 : Correct (atWord R23_104 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_104_15 : Correct (atWord R23_104 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_104_16 : Correct (atWord R23_104 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_17 : Correct (atWord R23_104 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_18 : Correct (atWord R23_104 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_19 : Correct (atWord R23_104 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_20 : Correct (atWord R23_104 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_21 : Correct (atWord R23_104 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_22 : Correct (atWord R23_104 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_104_23 : Correct (atWord R23_104 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_104 : wt ((2^3185768345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 3185768345 (R23_104.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_104_0 (.step W23_104_1 (.step W23_104_2 (.step W23_104_3 (.step W23_104_4 (.step W23_104_5 (.step W23_104_6 (.step W23_104_7 (.step W23_104_8 (.step W23_104_9 (.step W23_104_10 (.step W23_104_11 (.step W23_104_12 (.step W23_104_13 (.step W23_104_14 (.step W23_104_15 (.step W23_104_16 (.step W23_104_17 (.step W23_104_18 (.step W23_104_19 (.step W23_104_20 (.step W23_104_21 (.step W23_104_22 (.step W23_104_23 (.nil _)))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G1822 (r : ℕ) (hr : r ∈ ([2114138345, 2175374345, 3093914345, 3308240345, 3798128345, 3981836345, 5482118345, 6737456345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_69
  · exact c22_71
  · exact c22_101
  · exact c22_108
  · exact c22_124
  · exact c22_130
  · exact c22_179
  · exact c22_220

set_option maxRecDepth 8192 in
theorem finite_G1823 (r : ℕ) (hr : r ∈ ([2450936345, 3185768345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact c23_80
  · exact c23_104

end PascalCertified18
