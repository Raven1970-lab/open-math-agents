import PascalCertCommon

namespace PascalCertified20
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
private def R22_103 : RowInfo := ⟨2143861251406875,3155150345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1665611741142952,6620,1530047502246217,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875,195580324128750,492388359560625,368734704463125]⟩,⟨3536379000,2358376415982863,1174,626243976054643,[1057716159327101,628881715603976,1543654512199601,1061585474151476,1686741361572101,760851623832101,632490205048976,75636700155851,1752427417165226,1659368530647101,555524778825851,1956613964104601]⟩,⟨130977000,1539234469389318,0,464125962952925,[]⟩,⟨1178793000,4030469910385666,13,1200882876634662,[483266988548409,962167449158409,1422531733806534]⟩,⟨196465500,3956486720729904,1,742400902788686,[]⟩,⟨196465500,669858698255077,0,1512273998135286,[]⟩,⟨1768189500,1758686343159436,2,1700934438793126,[1490367165860626]⟩,⟨1768189500,1628628662662013,0,1268249011335274,[386301742316524]⟩,⟨589396500,231302995594086,3,629895167970275,[453851797520900]⟩,⟨589396500,2361269753850851,2,120312599882124,[598838847545874]⟩,⟨196465500,338655140684875,1,510709953365117,[]⟩,⟨196465500,528129118521859,0,2073183692638266,[]⟩,⟨353637900,2298864882095608,2,2051368471758364,[1216811321735304]⟩,⟨1768189500,4204417052353955,0,1162846291467772,[1317173565447772]⟩,⟨589396500,808852962383623,3,2088532046900453,[1576702929732953]⟩,⟨196465500,2225685184999955,1,1781883076778298,[]⟩,⟨130977000,140921788603951,0,1792203847923203,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_103_0 : Correct (atWord R22_103 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W22_103_1 : Correct (atWord R22_103 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W22_103_2 : Correct (atWord R22_103 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_103_3 : Correct (atWord R22_103 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_103_4 : Correct (atWord R22_103 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_103_5 : Correct (atWord R22_103 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_6 : Correct (atWord R22_103 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_103_7 : Correct (atWord R22_103 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_103_8 : Correct (atWord R22_103 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_103_9 : Correct (atWord R22_103 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_103_10 : Correct (atWord R22_103 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_103_11 : Correct (atWord R22_103 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_12 : Correct (atWord R22_103 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_103_13 : Correct (atWord R22_103 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_103_14 : Correct (atWord R22_103 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_103_15 : Correct (atWord R22_103 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_103_16 : Correct (atWord R22_103 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_17 : Correct (atWord R22_103 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_18 : Correct (atWord R22_103 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_19 : Correct (atWord R22_103 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_20 : Correct (atWord R22_103 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_21 : Correct (atWord R22_103 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_103_22 : Correct (atWord R22_103 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_103 : wt ((2^3155150345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 3155150345 (R22_103.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_103_0 (.step W22_103_1 (.step W22_103_2 (.step W22_103_3 (.step W22_103_4 (.step W22_103_5 (.step W22_103_6 (.step W22_103_7 (.step W22_103_8 (.step W22_103_9 (.step W22_103_10 (.step W22_103_11 (.step W22_103_12 (.step W22_103_13 (.step W22_103_14 (.step W22_103_15 (.step W22_103_16 (.step W22_103_17 (.step W22_103_18 (.step W22_103_19 (.step W22_103_20 (.step W22_103_21 (.step W22_103_22 (.nil _))))))))))))))))))))))))
private def R22_142 : RowInfo := ⟨2143861251406875,4349252345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1442872909827953,570,1418678086588717,[1289701110555592,667543137009967,1762012078839967,626025315898717,1280608565610592,2138446933260592,1340313869627467,1106682754176217,1365306754824967,457071233726842]⟩,⟨3536379000,966258720264112,1530,2074046379602143,[1725148547833393,1297042544728393,232967077665268,1954836313640893,158618198919643,1094881626785893,954618096517768,1988060935916518,2043694230900268,1286261824558393]⟩,⟨130977000,3321145119909318,1,1355081288212925,[]⟩,⟨1178793000,21170946715666,3,1340094646206537,[601089358829037]⟩,⟨196465500,2230260778038654,0,2023149182849936,[]⟩,⟨196465500,3843887044493827,1,955426919847786,[]⟩,⟨1768189500,2037109882303186,15,1840146208365001,[982107907245663,869011082126913,975105538905663]⟩,⟨1768189500,2185475740949513,11,1546672550479024,[1178380776689093,1872610518409718,930832252973468]⟩,⟨589396500,3739439588805336,1,240102213169025,[64058842719650]⟩,⟨589396500,3976126280884600,2,927740863398999,[2018798897178999]⟩,⟨196465500,784132803314875,0,733448784680117,[]⟩,⟨196465500,472444410693109,0,2045341338723891,[]⟩,⟨353637900,3802351993471858,1,659250776039614,[]⟩,⟨1768189500,3090722895778954,10,605999213180272,[1612918067284679,755164215336554,823840362360929]⟩,⟨589396500,2145285950273622,2,612887289438578,[1938653530619828]⟩,⟨196465500,1891576938027454,1,1614828953292048,[]⟩,⟨130977000,3760427797472700,0,1458095600950703,[]⟩,⟨1746360,1612743927983999,0,1601584072595550,[]⟩,⟨83160,2723170163332501,1,2067569630878499,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_142_0 : Correct (atWord R22_142 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W22_142_1 : Correct (atWord R22_142 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W22_142_2 : Correct (atWord R22_142 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_142_3 : Correct (atWord R22_142 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_142_4 : Correct (atWord R22_142 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_142_5 : Correct (atWord R22_142 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_6 : Correct (atWord R22_142 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_142_7 : Correct (atWord R22_142 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_142_8 : Correct (atWord R22_142 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_142_9 : Correct (atWord R22_142 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_142_10 : Correct (atWord R22_142 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_142_11 : Correct (atWord R22_142 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_12 : Correct (atWord R22_142 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_13 : Correct (atWord R22_142 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_142_14 : Correct (atWord R22_142 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_142_15 : Correct (atWord R22_142 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_142_16 : Correct (atWord R22_142 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_17 : Correct (atWord R22_142 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_18 : Correct (atWord R22_142 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_19 : Correct (atWord R22_142 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_20 : Correct (atWord R22_142 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_21 : Correct (atWord R22_142 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_142_22 : Correct (atWord R22_142 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_142 : wt ((2^4349252345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4349252345 (R22_142.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_142_0 (.step W22_142_1 (.step W22_142_2 (.step W22_142_3 (.step W22_142_4 (.step W22_142_5 (.step W22_142_6 (.step W22_142_7 (.step W22_142_8 (.step W22_142_9 (.step W22_142_10 (.step W22_142_11 (.step W22_142_12 (.step W22_142_13 (.step W22_142_14 (.step W22_142_15 (.step W22_142_16 (.step W22_142_17 (.step W22_142_18 (.step W22_142_19 (.step W22_142_20 (.step W22_142_21 (.step W22_142_22 (.nil _))))))))))))))))))))))))
private def R22_150 : RowInfo := ⟨2143861251406875,4594196345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,737533277330453,119,1066008270339967,[324499508190592,621139213819342,1409342262591217,1804684964940592,1234204642419967,1785777117011842,375112267262467,1060278830985592,1012636938576217]⟩,⟨3536379000,2989469771375363,398,941790653750893,[2124222287272768,471052711935268,1244572603220893,210048801673393,1476489617533393,2106487152341518,1353691835957143,1162071103123393,911438505049018]⟩,⟨130977000,3246898842804318,0,1317958149660425,[]⟩,⟨1178793000,3046706738744416,1,709001290814037,[]⟩,⟨196465500,1766221546132405,1,1791129566896811,[]⟩,⟨196465500,1746429716277577,1,2050559507146536,[]⟩,⟨1768189500,2204164005789437,29,1923673270108126,[1158442815370038,1351611883309413,2070238126204413,559610852265663]⟩,⟨1768189500,3948824822193262,17,284485839694024,[955641945374093,1037339900978468,1014359314716593,402558219179093]⟩,⟨589396500,2699991709335337,0,1864239524840900,[]⟩,⟨589396500,1229014027999601,0,1698045988363374,[]⟩,⟨196465500,2194812068309875,1,1438788417177617,[]⟩,⟨196465500,1010729919704359,0,170622841822641,[]⟩,⟨353637900,3561051592880609,1,538600575743989,[1764377615384679]⟩,⟨1768189500,2422506401833954,28,271890966207772,[267204294756554,1247045801157179,703190162065304,2110451956011554]⟩,⟨589396500,2089601242444873,0,585044935524203,[]⟩,⟨196465500,833567489281204,0,1085824228918923,[]⟩,⟨130977000,1644408899980201,0,400086152204453,[]⟩,⟨1746360,2002536882785249,1,1796480549996175,[]⟩,⟨83160,384412434525001,0,898190766474749,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_150_0 : Correct (atWord R22_150 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_150_1 : Correct (atWord R22_150 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_150_2 : Correct (atWord R22_150 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_150_3 : Correct (atWord R22_150 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_4 : Correct (atWord R22_150 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_5 : Correct (atWord R22_150 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_6 : Correct (atWord R22_150 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_150_7 : Correct (atWord R22_150 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_150_8 : Correct (atWord R22_150 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_150_9 : Correct (atWord R22_150 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_10 : Correct (atWord R22_150 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_11 : Correct (atWord R22_150 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_12 : Correct (atWord R22_150 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_150_13 : Correct (atWord R22_150 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W22_150_14 : Correct (atWord R22_150 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_150_15 : Correct (atWord R22_150 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_16 : Correct (atWord R22_150 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_17 : Correct (atWord R22_150 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_18 : Correct (atWord R22_150 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_19 : Correct (atWord R22_150 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_20 : Correct (atWord R22_150 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_21 : Correct (atWord R22_150 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_150_22 : Correct (atWord R22_150 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_150 : wt ((2^4594196345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4594196345 (R22_150.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_150_0 (.step W22_150_1 (.step W22_150_2 (.step W22_150_3 (.step W22_150_4 (.step W22_150_5 (.step W22_150_6 (.step W22_150_7 (.step W22_150_8 (.step W22_150_9 (.step W22_150_10 (.step W22_150_11 (.step W22_150_12 (.step W22_150_13 (.step W22_150_14 (.step W22_150_15 (.step W22_150_16 (.step W22_150_17 (.step W22_150_18 (.step W22_150_19 (.step W22_150_20 (.step W22_150_21 (.step W22_150_22 (.nil _))))))))))))))))))))))))
private def R22_157 : RowInfo := ⟨2143861251406875,4808522345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3336152976005453,643,221456868270592,[1623809357528092,1920449063156842,564790860521842,960133562871217,389653240350592,941225714942467,1674422116599967,215727428916217,168085536506842]⟩,⟨3536379000,2079952876839112,509,487032206482768,[1669463840004643,16294264667143,789814155952768,1899151605812143,1021731170265268,1651728705073393,898933388689018,707312655855268,456680057780893]⟩,⟨130977000,1038072098930569,1,213544777723550,[]⟩,⟨1178793000,4086154618214416,0,1228725230549037,[]⟩,⟨196465500,1896152531066154,0,1856095059363686,[]⟩,⟨196465500,447119866940077,1,1400904582477786,[]⟩,⟨1768189500,1814371050988187,59,1728776792707501,[508787890701288,701956958640663,1420583201535663,2053817179003788,1639217902009413]⟩,⟨1768189500,1739998078319513,43,1323933719164024,[760745467973468,842443423577843,819462837315968,207661741778468,867789287871593]⟩,⟨589396500,1790474814799086,0,1409481077572775,[]⟩,⟨589396500,969152058132100,1,1568115003429624,[]⟩,⟨196465500,1285295173773625,1,984029969909492,[]⟩,⟨196465500,3089625678644358,0,1210070721292641,[]⟩,⟨353637900,1742017803808109,0,1772944932614614,[]⟩,⟨1768189500,3981678221038955,43,1051476875810272,[1501548651627179,337528906620929,1937534518935929,1200935061475304,1878692900365304]⟩,⟨589396500,3648773061649872,1,1364630845126703,[]⟩,⟨196465500,443774534479954,1,890927751518298,[]⟩,⟨130977000,864822990377701,0,10293197403203,[]⟩,⟨1746360,3951501656791498,1,627101685592425,[]⟩,⟨83160,1553791298928751,1,1482880198676624,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_157_0 : Correct (atWord R22_157 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_157_1 : Correct (atWord R22_157 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_157_2 : Correct (atWord R22_157 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_157_3 : Correct (atWord R22_157 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_4 : Correct (atWord R22_157 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_5 : Correct (atWord R22_157 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_6 : Correct (atWord R22_157 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_157_7 : Correct (atWord R22_157 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_157_8 : Correct (atWord R22_157 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_157_9 : Correct (atWord R22_157 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_10 : Correct (atWord R22_157 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_11 : Correct (atWord R22_157 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_12 : Correct (atWord R22_157 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_13 : Correct (atWord R22_157 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_157_14 : Correct (atWord R22_157 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_157_15 : Correct (atWord R22_157 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_16 : Correct (atWord R22_157 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_17 : Correct (atWord R22_157 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_18 : Correct (atWord R22_157 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_19 : Correct (atWord R22_157 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_20 : Correct (atWord R22_157 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_21 : Correct (atWord R22_157 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_157_22 : Correct (atWord R22_157 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_157 : wt ((2^4808522345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4808522345 (R22_157.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_157_0 (.step W22_157_1 (.step W22_157_2 (.step W22_157_3 (.step W22_157_4 (.step W22_157_5 (.step W22_157_6 (.step W22_157_7 (.step W22_157_8 (.step W22_157_9 (.step W22_157_10 (.step W22_157_11 (.step W22_157_12 (.step W22_157_13 (.step W22_157_14 (.step W22_157_15 (.step W22_157_16 (.step W22_157_17 (.step W22_157_18 (.step W22_157_19 (.step W22_157_20 (.step W22_157_21 (.step W22_157_22 (.nil _))))))))))))))))))))))))
private def R22_158 : RowInfo := ⟨2143861251406875,4839140345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,32193644832953,361,713338454091217,[1503159157232467,574735290628717,1056672446342467,839483362575592,1187800719229342,1433107300763092,1553771916304342,1013874907794967]⟩,⟨3536379000,724958319672862,80,1953396179306518,[379434775305268,1788924130549018,112316877369643,609122541112768,650499784740268,974231426490268,1752765575396518,336081270330268]⟩,⟨130977000,3172652565699318,0,1280835011107925,[]⟩,⟨1178793000,1784520027959417,0,77907935421537,[]⟩,⟨196465500,1302182314226154,0,1559109950943686,[]⟩,⟨196465500,3936694890875076,1,1001830843038411,[]⟩,⟨1768189500,2371218129275687,9,2007200331851251,[1334777723494413,1834212684491913,1021509462096288,735945760390038,627612376453788]⟩,⟨1768189500,1424451400623263,35,1166160380315899,[732903114059093,202069283547218,1097886376459718,179819387864093,227415147840968]⟩,⟨589396500,1660543829865336,1,1344515585105900,[]⟩,⟨589396500,2769624277928350,0,324489861920874,[]⟩,⟨196465500,3605491333304874,1,266798268242,[]⟩,⟨196465500,1549015428715609,1,439765596328266,[]⟩,⟨353637900,3319751192289358,1,417950375448364,[]⟩,⟨1768189500,1754289907888954,59,2081643970642147,[1065351773635304,1738927386977804,582539961769679,764738183483429,1136230129315304]⟩,⟨589396500,2033916534616122,1,557202581609828,[]⟩,⟨196465500,4063280543348704,1,556819504545798,[]⟩,⟨130977000,3816112505301451,0,1485937954865078,[]⟩,⟨1746360,2392329837586499,1,1991377027396800,[]⟩,⟨83160,2333377208531251,1,1872673153477874,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_158_0 : Correct (atWord R22_158 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W22_158_1 : Correct (atWord R22_158 1) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))










private theorem W22_158_2 : Correct (atWord R22_158 2) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_158_3 : Correct (atWord R22_158 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_4 : Correct (atWord R22_158 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_5 : Correct (atWord R22_158 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_6 : Correct (atWord R22_158 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_158_7 : Correct (atWord R22_158 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_158_8 : Correct (atWord R22_158 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_158_9 : Correct (atWord R22_158 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_10 : Correct (atWord R22_158 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_11 : Correct (atWord R22_158 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_12 : Correct (atWord R22_158 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_13 : Correct (atWord R22_158 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_158_14 : Correct (atWord R22_158 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_158_15 : Correct (atWord R22_158 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_16 : Correct (atWord R22_158 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_17 : Correct (atWord R22_158 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_18 : Correct (atWord R22_158 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_19 : Correct (atWord R22_158 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_20 : Correct (atWord R22_158 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_21 : Correct (atWord R22_158 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_158_22 : Correct (atWord R22_158 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_158 : wt ((2^4839140345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4839140345 (R22_158.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_158_0 (.step W22_158_1 (.step W22_158_2 (.step W22_158_3 (.step W22_158_4 (.step W22_158_5 (.step W22_158_6 (.step W22_158_7 (.step W22_158_8 (.step W22_158_9 (.step W22_158_10 (.step W22_158_11 (.step W22_158_12 (.step W22_158_13 (.step W22_158_14 (.step W22_158_15 (.step W22_158_16 (.step W22_158_17 (.step W22_158_18 (.step W22_158_19 (.step W22_158_20 (.step W22_158_21 (.step W22_158_22 (.nil _))))))))))))))))))))))))
private def R22_184 : RowInfo := ⟨2143861251406875,5635208345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,4171423593436703,22,639092176986217,[510115200953092,2031818478814342,982426169237467,1990300657703092,501022656008092]⟩,⟨3536379000,4084602358674113,55,1489356947400268,[1140459115631518,712353112526518,1792138896870268,1370146881439018,1717790018124643]⟩,⟨130977000,2931352165108069,1,1160184810812300,[]⟩,⟨1178793000,1970135720721916,8,170715781802787,[1485591729465909,433162724785284,2118590581665909]⟩,⟨196465500,3009846687641155,0,269080886244311,[]⟩,⟨196465500,335750451282576,0,1345219874649036,[]⟩,⟨1768189500,3986074656309436,34,670767343961251,[1378997750203126,375423646156876,1391771465298751,1405256502097501,1041869308539376]⟩,⟨1768189500,1795682786148263,15,1351776073078399,[163562911001524,1971174319674649,397369651359649,436263792579649,664848148524649]⟩,⟨589396500,2570060724401586,3,1799274032374025,[1623230661924650]⟩,⟨589396500,2416954461679600,0,148154953796499,[1239212987576499]⟩,⟨196465500,3902476441724874,0,148759352478242,[]⟩,⟨196465500,82651455891859,1,1850444861323266,[]⟩,⟨353637900,1463594264664358,0,1633733163042739,[]⟩,⟨1768189500,3870308805381455,25,995792167981522,[1762651228077772,458912533385272,1643321999054647,744928771702147,1367243927980897]⟩,⟨589396500,2924871859876123,0,1002680244239828,[184585234014203]⟩,⟨196465500,3840541712033705,0,445450088888298,[]⟩,⟨130977000,3370634842671450,1,1263199123550078,[]⟩,⟨1746360,443365063580248,0,1016894640393675,[]⟩,⟨83160,1163998344127501,0,1287983721275999,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_184_0 : Correct (atWord R22_184 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_184_1 : Correct (atWord R22_184 1) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_184_2 : Correct (atWord R22_184 2) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_184_3 : Correct (atWord R22_184 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_184_4 : Correct (atWord R22_184 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_184_5 : Correct (atWord R22_184 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_6 : Correct (atWord R22_184 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_184_7 : Correct (atWord R22_184 7) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W22_184_8 : Correct (atWord R22_184 8) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_184_9 : Correct (atWord R22_184 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_184_10 : Correct (atWord R22_184 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_184_11 : Correct (atWord R22_184 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_12 : Correct (atWord R22_184 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_13 : Correct (atWord R22_184 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W22_184_14 : Correct (atWord R22_184 14) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_184_15 : Correct (atWord R22_184 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_184_16 : Correct (atWord R22_184 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_17 : Correct (atWord R22_184 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_18 : Correct (atWord R22_184 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_19 : Correct (atWord R22_184 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_20 : Correct (atWord R22_184 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_21 : Correct (atWord R22_184 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_184_22 : Correct (atWord R22_184 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_184 : wt ((2^5635208345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5635208345 (R22_184.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_184_0 (.step W22_184_1 (.step W22_184_2 (.step W22_184_3 (.step W22_184_4 (.step W22_184_5 (.step W22_184_6 (.step W22_184_7 (.step W22_184_8 (.step W22_184_9 (.step W22_184_10 (.step W22_184_11 (.step W22_184_12 (.step W22_184_13 (.step W22_184_14 (.step W22_184_15 (.step W22_184_16 (.step W22_184_17 (.step W22_184_18 (.step W22_184_19 (.step W22_184_20 (.step W22_184_21 (.step W22_184_22 (.nil _))))))))))))))))))))))))
private def R22_199 : RowInfo := ⟨2143861251406875,6094478345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1776981156800453,10,1585732210074967,[844223447925592,1140863153554342,1929066202326217]⟩,⟨3536379000,910574012435363,0,2046204025687768,[1084774407802768,1575466083872143,205124723750893]⟩,⟨130977000,648279144129318,1,18648300322925,[]⟩,⟨1178793000,1747396889406917,1,59346366145287,[1157936437116537,1540000443726537,387422777933412]⟩,⟨196465500,2675738440668654,0,102026762758061,[]⟩,⟨196465500,1226705776542576,1,1790697537279036,[]⟩,⟨1768189500,3763335824994437,10,559397928303751,[961362441487501,1489117802731876,1280402049641251]⟩,⟨1768189500,1350205123518262,9,1129037241763399,[1472153544977149,2054701381417774,174630820044649]⟩,⟨589396500,621095950395336,0,824791645370900,[]⟩,⟨589396500,3697702741740850,0,788529093827124,[]⟩,⟨196465500,115916309369875,1,399340537707617,[]⟩,⟨196465500,2699832723843109,1,1015174243892016,[]⟩,⟨353637900,3690982577814359,3,603566068210864,[158219467452739]⟩,⟨1768189500,473541627827705,5,1441269830611522,[1289331211533397,291858409899022,2088799661684647]⟩,⟨589396500,140636468438623,0,1754423799927953,[]⟩,⟨196465500,2392739308486204,0,1865410138521423,[]⟩,⟨130977000,475030035576451,0,1959257971409453,[]⟩,⟨1746360,2782122792387749,1,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_199_0 : Correct (atWord R22_199 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_199_1 : Correct (atWord R22_199 1) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_199_2 : Correct (atWord R22_199 2) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_199_3 : Correct (atWord R22_199 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_199_4 : Correct (atWord R22_199 4) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_199_5 : Correct (atWord R22_199 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_6 : Correct (atWord R22_199 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W22_199_7 : Correct (atWord R22_199 7) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W22_199_8 : Correct (atWord R22_199 8) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_199_9 : Correct (atWord R22_199 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_10 : Correct (atWord R22_199 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_11 : Correct (atWord R22_199 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_12 : Correct (atWord R22_199 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_199_13 : Correct (atWord R22_199 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))





private theorem W22_199_14 : Correct (atWord R22_199 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_199_15 : Correct (atWord R22_199 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_16 : Correct (atWord R22_199 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_17 : Correct (atWord R22_199 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_18 : Correct (atWord R22_199 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_19 : Correct (atWord R22_199 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_20 : Correct (atWord R22_199 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_21 : Correct (atWord R22_199 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_199_22 : Correct (atWord R22_199 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_199 : wt ((2^6094478345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 6094478345 (R22_199.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_199_0 (.step W22_199_1 (.step W22_199_2 (.step W22_199_3 (.step W22_199_4 (.step W22_199_5 (.step W22_199_6 (.step W22_199_7 (.step W22_199_8 (.step W22_199_9 (.step W22_199_10 (.step W22_199_11 (.step W22_199_12 (.step W22_199_13 (.step W22_199_14 (.step W22_199_15 (.step W22_199_16 (.step W22_199_17 (.step W22_199_18 (.step W22_199_19 (.step W22_199_20 (.step W22_199_21 (.step W22_199_22 (.nil _))))))))))))))))))))))))
private def R23_129 : RowInfo := ⟨49308808782358125,3951218345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,10092564192560408,7118,12175107482175592,[39303794988315592,9586377174248092,29669331485681842,40783980445065592,8055581351441842,32189627591509342,22203517736132467,44327296813924342,1402429893377467,49190471368521217,12608448358254967,365676836663092]⟩,⟨3536379000,83822183415616669,6773,30306554081840972,[39226733477021597,16040461618003472,12336681944749097,6892341194329097,16421626602829097,22067919707870972,20191832314869722,30652882197009722,35738093734755347,24947785272875972,23751260495034722,41921635484765972]⟩,⟨707275800,8420881646373811,3,26789028911088904,[40467602470502029]⟩,⟨235758600,48552818637424420,1,13031975207217165,[]⟩,⟨1178793000,88706890440248958,5,41738597228166122,[12453396111394247,40746756537996122,1938799291517372]⟩,⟨196465500,61117380311279688,1,1040315083339797,[]⟩,⟨353637900,3541591637410221,0,28143474841513084,[15790751523564334]⟩,⟨353637900,56413591988349420,3,23448890303925230,[14948787317096480]⟩,⟨1768189500,81487851411614778,3,35559328918700497,[3996463443278460]⟩,⟨196465500,84103624925078459,0,27534268190277927,[]⟩,⟨117879300,3611389152809880,1,23330305802973389,[]⟩,⟨39293100,2228569676645880,0,25427049064897545,[]⟩,⟨1768189500,93975157296945938,3,42390673767392137,[1746022776053565]⟩,⟨1768189500,13731750962748078,2,7522533085101242,[24207562479294844]⟩,⟨353637900,21295949995130341,3,13703298464214469,[34910072550253219]⟩,⟨117879300,88951116607124020,0,3806553839436435,[]⟩,⟨392931000,32809629395552419,0,16270834505715647,[]⟩,⟨130977000,45733096817477099,1,24372918062998812,[]⟩,⟨1746360,42862636979127000,1,26081249163566399,[]⟩,⟨83160,20387605095742498,1,36001697260315500,[]⟩,⟨3960,94329895061902501,0,23694128301689999,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_129_0 : Correct (atWord R23_129 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W23_129_1 : Correct (atWord R23_129 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W23_129_2 : Correct (atWord R23_129 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_129_3 : Correct (atWord R23_129 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_129_4 : Correct (atWord R23_129 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_129_5 : Correct (atWord R23_129 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_129_6 : Correct (atWord R23_129 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_129_7 : Correct (atWord R23_129 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_129_8 : Correct (atWord R23_129 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_129_9 : Correct (atWord R23_129 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_129_10 : Correct (atWord R23_129 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_11 : Correct (atWord R23_129 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_12 : Correct (atWord R23_129 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_129_13 : Correct (atWord R23_129 13) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_129_14 : Correct (atWord R23_129 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_129_15 : Correct (atWord R23_129 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_129_16 : Correct (atWord R23_129 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_17 : Correct (atWord R23_129 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_18 : Correct (atWord R23_129 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_19 : Correct (atWord R23_129 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_20 : Correct (atWord R23_129 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_21 : Correct (atWord R23_129 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_22 : Correct (atWord R23_129 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_129_23 : Correct (atWord R23_129 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_129 : wt ((2^3951218345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 3951218345 (R23_129.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_129_0 (.step W23_129_1 (.step W23_129_2 (.step W23_129_3 (.step W23_129_4 (.step W23_129_5 (.step W23_129_6 (.step W23_129_7 (.step W23_129_8 (.step W23_129_9 (.step W23_129_10 (.step W23_129_11 (.step W23_129_12 (.step W23_129_13 (.step W23_129_14 (.step W23_129_15 (.step W23_129_16 (.step W23_129_17 (.step W23_129_18 (.step W23_129_19 (.step W23_129_20 (.step W23_129_21 (.step W23_129_22 (.step W23_129_23 (.nil _)))))))))))))))))))))))))
private def R23_143 : RowInfo := ⟨49308808782358125,4379870345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,28152971098351658,938,46931645951953717,[7600634664480592,25048164381364342,38699534938577467,30519432635299342,38524397318406217,36932108541591217,48384611200283092,36206610255564967,38302829614562467,23918894798906842]⟩,⟨3536379000,53418332941119169,1764,10816906341778472,[39031836999620972,24421010146230347,46443565489858472,19560612225369722,14082868874021597,24016884481877222,35003964597317222,34745708222422847,7673000989065347,48335362560950972]⟩,⟨707275800,31158804009780060,0,3856210070282029,[]⟩,⟨235758600,36339306053651920,1,4781357663924040,[]⟩,⟨1178793000,86108270741573958,3,19000674864759872,[36880421278939247]⟩,⟨196465500,57089519778333438,0,39759748593597297,[]⟩,⟨353637900,42780749087402720,1,26324441052440584,[]⟩,⟨353637900,9118713472464421,0,4089173548796480,[]⟩,⟨1768189500,69664131782643528,0,6064995338739247,[1787636699404710,49269338368688460,9734207175115335]⟩,⟨196465500,7834136768967209,1,25845165386139177,[]⟩,⟨117879300,60391229568858631,0,2411417228639639,[]⟩,⟨39293100,29254214542865880,0,15357397732531920,[]⟩,⟨1768189500,54606068862019689,14,18418407047115262,[45272902728859815,25587424559648565,8144738556736065]⟩,⟨1768189500,45434911286583079,13,38381142006866867,[32393214530121094,22791716265101719,34144290112269844]⟩,⟨353637900,32989738639167840,1,17406331534826344,[]⟩,⟨117879300,62445195680639020,0,18423789644483310,[]⟩,⟨392931000,52689070090416168,2,17635109847520022,[2435132725898147]⟩,⟨130977000,28192413851420848,0,43472772848260062,[]⟩,⟨1746360,19475059691052001,1,18675183022342649,[]⟩,⟨83160,50401662615438748,0,27426252254688000,[]⟩,⟨3960,30014057519696251,0,27981850804503749,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_143_0 : Correct (atWord R23_143 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))












private theorem W23_143_1 : Correct (atWord R23_143 1) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))












private theorem W23_143_2 : Correct (atWord R23_143 2) := valid_of_gate _ 11 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_143_3 : Correct (atWord R23_143 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_4 : Correct (atWord R23_143 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_143_5 : Correct (atWord R23_143 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_143_6 : Correct (atWord R23_143 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_7 : Correct (atWord R23_143 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_8 : Correct (atWord R23_143 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_143_9 : Correct (atWord R23_143 9) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_143_10 : Correct (atWord R23_143 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_11 : Correct (atWord R23_143 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_12 : Correct (atWord R23_143 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_143_13 : Correct (atWord R23_143 13) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))





private theorem W23_143_14 : Correct (atWord R23_143 14) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_143_15 : Correct (atWord R23_143 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_16 : Correct (atWord R23_143 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_143_17 : Correct (atWord R23_143 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_143_18 : Correct (atWord R23_143 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_19 : Correct (atWord R23_143 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_20 : Correct (atWord R23_143 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_21 : Correct (atWord R23_143 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_22 : Correct (atWord R23_143 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_143_23 : Correct (atWord R23_143 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_143 : wt ((2^4379870345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 4379870345 (R23_143.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_143_0 (.step W23_143_1 (.step W23_143_2 (.step W23_143_3 (.step W23_143_4 (.step W23_143_5 (.step W23_143_6 (.step W23_143_7 (.step W23_143_8 (.step W23_143_9 (.step W23_143_10 (.step W23_143_11 (.step W23_143_12 (.step W23_143_13 (.step W23_143_14 (.step W23_143_15 (.step W23_143_16 (.step W23_143_17 (.step W23_143_18 (.step W23_143_19 (.step W23_143_20 (.step W23_143_21 (.step W23_143_22 (.step W23_143_23 (.nil _)))))))))))))))))))))))))
private def R23_180 : RowInfo := ⟨49308808782358125,5512736345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,13099538415312909,117,24397900850586217,[13855883510576842,33141008585809342,31172818597058092,32486958978581842,33754074014409967,40124698457106217]⟩,⟨3536379000,21455310647416668,64,26993313966030347,[33769632109804097,4151776496565347,30462054343007222,16442268586959722,245218978577222,27330124597687847]⟩,⟨707275800,29692440036956310,1,43856391860600779,[]⟩,⟨235758600,1610609937788171,1,280177114433415,[]⟩,⟨1178793000,98228975478965209,14,22917165982048622,[29521903843532210,18803133100267835,20320291872806585]⟩,⟨196465500,30824899252439688,1,45922189593312297,[]⟩,⟨353637900,69917763369280221,0,31317503187751834,[]⟩,⟨353637900,92998445031838171,1,16014981808787105,[]⟩,⟨1768189500,34434273296321029,112,7744817358239872,[48410226420271747,48371137487579872,4742547804206122,20230987499313622,61810926459247,30882370172240497]⟩,⟨196465500,55871478055902208,1,30569084766944802,[]⟩,⟨117879300,48437578954953631,1,45743400704045264,[]⟩,⟨39293100,73115202742644631,1,22280863072573170,[]⟩,⟨1768189500,76434474330889688,1,12181719770295262,[30740841517849012,20397923305044637,1875286338000262,1294986701345887,14374869052204012,29260519420082137]⟩,⟨1768189500,46530043873881829,22,30353263294888742,[17029007913129992,42214415221798742,34702047994523117,40770513456510617,16056236796669992,43214045541075617]⟩,⟨353637900,75532855420332840,0,2232248651491969,[]⟩,⟨117879300,95911705085717770,1,33013183095615810,[]⟩,⟨392931000,75519800300203668,1,48345226215075647,[]⟩,⟨130977000,25018385505182098,0,33310313669513187,[]⟩,⟨1746360,39744293340717000,1,48104551109837024,[]⟩,⟨83160,97566610146389999,1,20994668500467375,[]⟩,⟨3960,81466727553461251,1,34413434558724374,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_180_0 : Correct (atWord R23_180 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_180_1 : Correct (atWord R23_180 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_180_2 : Correct (atWord R23_180 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_180_3 : Correct (atWord R23_180 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_4 : Correct (atWord R23_180 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))





private theorem W23_180_5 : Correct (atWord R23_180 5) := valid_of_gate _ 4 (by decide) (by decide +kernel) (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_180_6 : Correct (atWord R23_180 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_7 : Correct (atWord R23_180 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_8 : Correct (atWord R23_180 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_180_9 : Correct (atWord R23_180 9) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_180_10 : Correct (atWord R23_180 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_11 : Correct (atWord R23_180 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_12 : Correct (atWord R23_180 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_180_13 : Correct (atWord R23_180 13) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_180_14 : Correct (atWord R23_180 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_180_15 : Correct (atWord R23_180 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_16 : Correct (atWord R23_180 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_17 : Correct (atWord R23_180 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_18 : Correct (atWord R23_180 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_19 : Correct (atWord R23_180 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_20 : Correct (atWord R23_180 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_21 : Correct (atWord R23_180 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_22 : Correct (atWord R23_180 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_180_23 : Correct (atWord R23_180 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_180 : wt ((2^5512736345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 5512736345 (R23_180.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_180_0 (.step W23_180_1 (.step W23_180_2 (.step W23_180_3 (.step W23_180_4 (.step W23_180_5 (.step W23_180_6 (.step W23_180_7 (.step W23_180_8 (.step W23_180_9 (.step W23_180_10 (.step W23_180_11 (.step W23_180_12 (.step W23_180_13 (.step W23_180_14 (.step W23_180_15 (.step W23_180_16 (.step W23_180_17 (.step W23_180_18 (.step W23_180_19 (.step W23_180_20 (.step W23_180_21 (.step W23_180_22 (.step W23_180_23 (.nil _)))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G2022 (r : ℕ) (hr : r ∈ ([3155150345, 4349252345, 4594196345, 4808522345, 4839140345, 5635208345, 6094478345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_103
  · exact c22_142
  · exact c22_150
  · exact c22_157
  · exact c22_158
  · exact c22_184
  · exact c22_199

set_option maxRecDepth 8192 in
theorem finite_G2023 (r : ℕ) (hr : r ∈ ([3951218345, 4379870345, 5512736345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact c23_129
  · exact c23_143
  · exact c23_180

end PascalCertified20
