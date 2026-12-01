import PascalCertCommon

namespace PascalCertified06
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
private def R22_174 : RowInfo := ⟨2143861251406875,5329028345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2909236882651703,105,7998821593717,[1716617203909342,481927444247467,351332813844967,1052941409252467,1094992872848092,727767668265592]⟩,⟨3536379000,483657919081612,115,1832745979010893,[1177582254184018,136944464962768,2135527928480893,1407270019991518,1142381370560893,853581226194643]⟩,⟨130977000,3024160011489318,1,1206588734002925,[]⟩,⟨1178793000,3547869109203166,5,959582476043412,[1838261545714659,1398364327150284]⟩,⟨196465500,374103850413654,0,1095070719037436,[]⟩,⟨196465500,4029502737256327,0,1048234766229036,[]⟩,⟨1768189500,2705326376248186,8,30393203930626,[1657421289346876,347581292242501,751397325268126,1683680041241251,1014026954625001,843418730994376]⟩,⟨1768189500,663427060297012,85,785648210152774,[1435030406424649,486248777574649,1975103039840899,1707731288002774,1323783857831524,1008491089787149]⟩,⟨589396500,3869370573739086,4,305067705635900,[129024335186525,1880415654095900]⟩,⟨589396500,1563122274972101,6,1865100111849624,[1424828680338999,215073776034624]⟩,⟨196465500,2139127360481124,0,1410946063263242,[]⟩,⟨196465500,2625586446738108,0,978051105339516,[]⟩,⟨353637900,2837150391106858,0,176649974857114,[343835160215239]⟩,⟨1768189500,417856919998954,103,1413427476697147,[648957071502772,570281949042772,2060957307770272,1775095866534022,1478613343638397,552619362280897]⟩,⟨589396500,1922547118958622,1,501517873781078,[1521018221904203,1375266161810453]⟩,⟨196465500,1947261645856205,1,1642671307206423,[]⟩,⟨130977000,3871797213130200,1,1513780308779453,[]⟩,⟨1746360,3171915747188999,0,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_174_0 : Correct (atWord R22_174 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_174_1 : Correct (atWord R22_174 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_174_2 : Correct (atWord R22_174 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_174_3 : Correct (atWord R22_174 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_174_4 : Correct (atWord R22_174 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_174_5 : Correct (atWord R22_174 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_6 : Correct (atWord R22_174 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_174_7 : Correct (atWord R22_174 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_174_8 : Correct (atWord R22_174 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_174_9 : Correct (atWord R22_174 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_174_10 : Correct (atWord R22_174 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_174_11 : Correct (atWord R22_174 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_12 : Correct (atWord R22_174 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_174_13 : Correct (atWord R22_174 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W22_174_14 : Correct (atWord R22_174 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_174_15 : Correct (atWord R22_174 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_174_16 : Correct (atWord R22_174 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_17 : Correct (atWord R22_174 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_18 : Correct (atWord R22_174 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_19 : Correct (atWord R22_174 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_20 : Correct (atWord R22_174 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_21 : Correct (atWord R22_174 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_174_22 : Correct (atWord R22_174 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_174 : wt ((2^5329028345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5329028345 (R22_174.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_174_0 (.step W22_174_1 (.step W22_174_2 (.step W22_174_3 (.step W22_174_4 (.step W22_174_5 (.step W22_174_6 (.step W22_174_7 (.step W22_174_8 (.step W22_174_9 (.step W22_174_10 (.step W22_174_11 (.step W22_174_12 (.step W22_174_13 (.step W22_174_14 (.step W22_174_15 (.step W22_174_16 (.step W22_174_17 (.step W22_174_18 (.step W22_174_19 (.step W22_174_20 (.step W22_174_21 (.step W22_174_22 (.nil _))))))))))))))))))))))))
private def R22_229 : RowInfo := ⟨2143861251406875,7013018345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1275818786341702,1,1335151024845592,[]⟩,⟨3536379000,3137962325585362,1,1016036930855893,[]⟩,⟨130977000,369855604985568,0,2023297782157925,[]⟩,⟨1178793000,1301919226776917,0,1980468786237162,[]⟩,⟨196465500,2007521946723655,1,1911779767192436,[]⟩,⟨196465500,3008616427062576,1,537791611132161,[]⟩,⟨1768189500,3317858162364437,1,336659096988751,[]⟩,⟨1768189500,459249798258262,1,683559579133399,[]⟩,⟨589396500,1010888905196586,1,1019688122771525,[]⟩,⟨589396500,1971476799049600,1,2069277373888374,[]⟩,⟨196465500,1118241050287374,1,900502908166367,[]⟩,⟨196465500,3646472756931859,0,1488494260436391,[]⟩,⟨353637900,3858036701300608,1,687093129953989,[]⟩,⟨1768189500,2255452278347704,1,188363904464647,[]⟩,⟨589396500,3147610691191123,1,1114049659897328,[]⟩,⟨196465500,3784857004204955,0,417607734973923,[]⟩,⟨130977000,3259265427013951,1,1207514415721328,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_229_0 : Correct (atWord R22_229 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_1 : Correct (atWord R22_229 1) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_2 : Correct (atWord R22_229 2) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_3 : Correct (atWord R22_229 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_4 : Correct (atWord R22_229 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_5 : Correct (atWord R22_229 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_6 : Correct (atWord R22_229 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_7 : Correct (atWord R22_229 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_8 : Correct (atWord R22_229 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_9 : Correct (atWord R22_229 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_10 : Correct (atWord R22_229 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_11 : Correct (atWord R22_229 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_12 : Correct (atWord R22_229 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_13 : Correct (atWord R22_229 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_14 : Correct (atWord R22_229 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_15 : Correct (atWord R22_229 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_16 : Correct (atWord R22_229 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_17 : Correct (atWord R22_229 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_18 : Correct (atWord R22_229 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_19 : Correct (atWord R22_229 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_20 : Correct (atWord R22_229 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_21 : Correct (atWord R22_229 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_229_22 : Correct (atWord R22_229 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_229 : wt ((2^7013018345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 7013018345 (R22_229.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_229_0 (.step W22_229_1 (.step W22_229_2 (.step W22_229_3 (.step W22_229_4 (.step W22_229_5 (.step W22_229_6 (.step W22_229_7 (.step W22_229_8 (.step W22_229_9 (.step W22_229_10 (.step W22_229_11 (.step W22_229_12 (.step W22_229_13 (.step W22_229_14 (.step W22_229_15 (.step W22_229_16 (.step W22_229_17 (.step W22_229_18 (.step W22_229_19 (.step W22_229_20 (.step W22_229_21 (.step W22_229_22 (.nil _))))))))))))))))))))))))
private def R24_264 : RowInfo := ⟨147926426347074375,8084648345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,164339204878197863,5379441859,115024762841876842,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375,66975744686915625,147323536911148125,121457072039428125,4047013195665000,88014546901503750,88739651282782500,31296108097443750,111694990439505000]⟩,⟨10609137000,21086088201784784,5838404933,126540652790666083,[90422014134373931,102491169015488306,26999667400755806,45586251025362056,70759749474417056,71653972538072681,114081272879370806,111965250543649556,56053365345902681,147086333061214556,109043653949483306,68844210083198306,27412041294184556,83078351530802681,106185944391201431,47271283118481431,49774276197523931,61595947049937056,21397670625002681,29274529765984556,90180281111970806,130598527482595181,147711705394005806,10157900351773931,83956478848789556,101355409531879556,38769232511809556,26359769531142056,111871701628189556,146748273023652056,127896416941465181,76000020940221431]⟩,⟨10609137000,206664177404522901,1950391270,62660409470754048,[90862230379033642,121703061481832392,45340655142210517,122479413671728642,86641105490895517,115550948287703017,60699496138644892,76228545644456767,8563901772604267,145542998468481142,130103830226325517,104641158848404267,17576746175852392,76941938061694267,67242472778659267,67530944763270517,95356182766800517,97523043320130517,100222280883838642,53476112512903642,11909004604299892,86372212768830517,129426090104516767,29120174009104267,110138786969574892,124499848910267392,56602759848563017,81387891458111767,24739305928793017,67284767606859892,95184937047313642,36139020232896142]⟩,⟨424365480,150892447588461791,2,85147299015522350,[55791978154969850]⟩,⟨1178793000,67421634186657253,21,71044106022255077,[122677467446887145,73794935709108395,63029759842464020,75846161237699645]⟩,⟨3536379000,189833954823194904,10,18347043583995843,[61782706232702376,62536003461411126,50247079611103626,136462078293120501]⟩,⟨757795500,49319438742174850,1,116810707154430253,[18946645283137452,116729874286164327]⟩,⟨212182740,105259200647189361,0,86602313782231150,[]⟩,⟨5304568500,80649342179850572,501,71680622630722707,[88255755067140207,63466581896132082,80282067176792082,75666769334066457,62988935977382082,5851756832402082,92402825779299582,66686310427526457,106534824854188332,147795780493271457]⟩,⟨5304568500,279293839497774815,1630,34276698942210848,[12320941509542723,116812060992347723,90995277775377098,72107564994255848,115769385796285223,36969648636645848,45371055475161473,86426136789338348,146246293830612098,54219564813580223]⟩,⟨1768189500,260588323060804050,9,41943011977757318,[119135504262093032,82949074932953657,138001839434509907,89583601618079282]⟩,⟨70727580,204049584413903640,0,100777112280557700,[]⟩,⟨5304568500,264621615431659402,404,106629499726658602,[6333189830245477,38247609577242352,138969873208324852,107984232193741102,25359001632529852,133753039990478602,142838132705796727,108442927326674227,81007746767356102,43014309872061727]⟩,⟨757795500,151357665258592754,0,49144904910656443,[136959246327810326,16594502727699701]⟩,⟨5304568500,223055037120155750,1165,48027047107236528,[121184737842424653,44556471420162153,124241647334001528,35126627217062778,128643953301064653,42930836522145903,89473750443083403,54408817406770278,129338843937250278,33774636181667778]⟩,⟨212182740,148975071820203700,0,90033905546048000,[]⟩,⟨3536379000,81625601825788663,11,79931920307648267,[92360273844196850,43211673250432475,62081657319371225,139258773634839350]⟩,⟨1178793000,168813985516528984,4,67556294315848908,[3209394875671206,50046548571586206,45680407481093706,84923955475218081]⟩,⟨392931000,188166943787449951,0,68374623022555598,[]⟩,⟨5239080,194180995109540248,0,90985130564388300,[]⟩,⟨249480,251422463270632501,0,38192563117335374,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_264_0 : Correct (atWord R24_264 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


































private theorem W24_264_1 : Correct (atWord R24_264 1) := valid_of_gate _ 33 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


































private theorem W24_264_2 : Correct (atWord R24_264 2) := valid_of_gate _ 33 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


































private theorem W24_264_3 : Correct (atWord R24_264 3) := valid_of_gate _ 33 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_264_4 : Correct (atWord R24_264 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_264_5 : Correct (atWord R24_264 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_264_6 : Correct (atWord R24_264 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_264_7 : Correct (atWord R24_264 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_264_8 : Correct (atWord R24_264 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_264_9 : Correct (atWord R24_264 9) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W24_264_10 : Correct (atWord R24_264 10) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_264_11 : Correct (atWord R24_264 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_264_12 : Correct (atWord R24_264 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W24_264_13 : Correct (atWord R24_264 13) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W24_264_14 : Correct (atWord R24_264 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W24_264_15 : Correct (atWord R24_264 15) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_264_16 : Correct (atWord R24_264 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_264_17 : Correct (atWord R24_264 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_264_18 : Correct (atWord R24_264 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_264_19 : Correct (atWord R24_264 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_264_20 : Correct (atWord R24_264 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_264_21 : Correct (atWord R24_264 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_264_22 : Correct (atWord R24_264 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_264_23 : Correct (atWord R24_264 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_264_24 : Correct (atWord R24_264 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_264 : wt ((2^8084648345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 8084648345 (R24_264.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_264_0 (.step W24_264_1 (.step W24_264_2 (.step W24_264_3 (.step W24_264_4 (.step W24_264_5 (.step W24_264_6 (.step W24_264_7 (.step W24_264_8 (.step W24_264_9 (.step W24_264_10 (.step W24_264_11 (.step W24_264_12 (.step W24_264_13 (.step W24_264_14 (.step W24_264_15 (.step W24_264_16 (.step W24_264_17 (.step W24_264_18 (.step W24_264_19 (.step W24_264_20 (.step W24_264_21 (.step W24_264_22 (.step W24_264_23 (.step W24_264_24 (.nil _))))))))))))))))))))))))))
private def R24_535 : RowInfo := ⟨147926426347074375,16382126345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,45043999139739112,208608,145419332531736217,[144677823769586842,31349817150651217,96453857741629342,45396530410213717,72696246355982467,128988211367153092,18240622695653092,132550435583940592,119639626183089967,60234605087889967,96543864625457467,56430896835576217,57975321801004342,73532864624093092,33035804904114967,74006686068047467,110239402033509967,31120784482425592,75339144831308092]⟩,⟨10609137000,177040393260837284,306779,82317713990000458,[11818838601307333,136167863614122958,84321356299419208,127668387182949208,77427437461589833,98257759919307958,64511126528336083,63501067947657958,33236401736902333,46704435083919208,16486771471010458,71840708796971083,146692435253476708,47217577755939208,125474465641764208,5739856701691708,30099993257549833,30355866610683583,122618318055095458]⟩,⟨10609137000,243341838294392901,298292,10251818619262173,[69598032504125298,97336663592026548,20507317575464673,86622744640432173,50328451214024673,63929615087808423,33211807127999673,117975655295356548,79441650358415298,105802253343787173,72293467435923423,4687568158743423,137126935943622798,131408277532765923,57668386382827173,129697474054398423,115327679936577798,33668340388527798,46270024649724048]⟩,⟨424365480,194771997357516791,3,4181733832519850,[140496311697412075]⟩,⟨1178793000,204127591906238503,1,94375998602501327,[]⟩,⟨3536379000,173295596598056155,224,74393702013632718,[137486066525888001,75761121570739251,2831550894923001,12786342205466751,40930076942359251,62763441723107376,92776313110686126,50661217261884876]⟩,⟨757795500,227046464562268600,1,83474128734285253,[40638883314058378]⟩,⟨212182740,271069698991930610,0,118054892920836775,[]⟩,⟨5304568500,88482324414428073,279342,62733946239570207,[59708061520267707,4292299043447082,84198558294080832,85708578312517707,119583160700668332,61220917983455832,108876218511971457,142575286413474582,71861813446153332,42069081895751457,113655177416945832,66189754951550832,37881612389531457,97769710335086457,79200247605459582,99703033141247082,92014433764918332,294289422532707,67500161380187082]⟩,⟨5304568500,154170301006573565,898954,48893934747257723,[123411933627898973,73545043009408973,28433508529776473,99587968307743973,117523454092890848,109471138229678348,34261956263325848,120338123857047098,19368687042805223,36678881847523973,74462553054735848,46201764410151473,111861983314122098,63691209428567723,76391693741588348,37397148263265848,103703951487857723,19528544602542098,124052318680080848]⟩,⟨1768189500,292607030062335301,62,57952365478522943,[51241307104324193,105823830853470443,28574660109636068,70238583360407318,113808792361744193]⟩,⟨70727580,112503924743438640,0,145046455004413950,[]⟩,⟨5304568500,45316674432765652,676766,22703364244094227,[88403168385184852,139306073501785477,29317402708877977,112875205698032977,42806876752204852,69121655770576102,134865938701647352,87301299921025477,48534281318556727,131515872181221727,34465523426899852,122360449598170477,32725340189194852,45787045275411727,79068338070505477,127021291377383602,132833522277271102,97346483553602977,123561574105122352]⟩,⟨757795500,140647639786196504,2,120968897225105818,[27477832591408318]⟩,⟨5304568500,281449734063238251,701945,122245481858322153,[73815613049434653,19851022713473403,5512569458468403,620669932514028,142528007119699653,39970266222584028,106420463192299653,74724454979625903,145673024900350278,108605602718869653,5731195498855278,89633694171719028,44867091682669653,134166734906655903,20660483471575278,40305293750102778,101659381676429028,23885161907929653,60998723974444653]⟩,⟨212182740,266469805338866201,0,103760186025834875,[]⟩,⟨3536379000,211092547527632413,183,61054804353702017,[95060982173891225,4566486017279975,5060516502731225,90506811930768725,40862503893523100,37574431573243100,32152132143614975,94079762112022475]⟩,⟨1178793000,289761170920573984,0,5829795687679533,[]⟩,⟨392931000,180649508230568701,0,13163235210349973,[]⟩,⟨5239080,102969443686047748,0,32516187344200800,[]⟩,⟨249480,45611783135572501,1,12466228100452874,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_535_0 : Correct (atWord R24_535 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





















private theorem W24_535_1 : Correct (atWord R24_535 1) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





















private theorem W24_535_2 : Correct (atWord R24_535 2) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





















private theorem W24_535_3 : Correct (atWord R24_535 3) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_535_4 : Correct (atWord R24_535 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_535_5 : Correct (atWord R24_535 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W24_535_6 : Correct (atWord R24_535 6) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_535_7 : Correct (atWord R24_535 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_535_8 : Correct (atWord R24_535 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





















private theorem W24_535_9 : Correct (atWord R24_535 9) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





















private theorem W24_535_10 : Correct (atWord R24_535 10) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_535_11 : Correct (atWord R24_535 11) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_535_12 : Correct (atWord R24_535 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





















private theorem W24_535_13 : Correct (atWord R24_535 13) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_535_14 : Correct (atWord R24_535 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))





















private theorem W24_535_15 : Correct (atWord R24_535 15) := valid_of_gate _ 20 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_535_16 : Correct (atWord R24_535 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W24_535_17 : Correct (atWord R24_535 17) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_535_18 : Correct (atWord R24_535 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_19 : Correct (atWord R24_535 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_20 : Correct (atWord R24_535 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_21 : Correct (atWord R24_535 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_22 : Correct (atWord R24_535 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_23 : Correct (atWord R24_535 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_535_24 : Correct (atWord R24_535 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_535 : wt ((2^16382126345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 16382126345 (R24_535.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_535_0 (.step W24_535_1 (.step W24_535_2 (.step W24_535_3 (.step W24_535_4 (.step W24_535_5 (.step W24_535_6 (.step W24_535_7 (.step W24_535_8 (.step W24_535_9 (.step W24_535_10 (.step W24_535_11 (.step W24_535_12 (.step W24_535_13 (.step W24_535_14 (.step W24_535_15 (.step W24_535_16 (.step W24_535_17 (.step W24_535_18 (.step W24_535_19 (.step W24_535_20 (.step W24_535_21 (.step W24_535_22 (.step W24_535_23 (.step W24_535_24 (.nil _))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G622 (r : ℕ) (hr : r ∈ ([5329028345, 7013018345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact c22_174
  · exact c22_229

set_option maxRecDepth 8192 in
theorem finite_G624 (r : ℕ) (hr : r ∈ ([8084648345, 16382126345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact c24_264
  · exact c24_535

end PascalCertified06
