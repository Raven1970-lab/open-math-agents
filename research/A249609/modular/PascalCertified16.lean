import PascalCertCommon

namespace PascalCertified16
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
private def R22_53 : RowInfo := ⟨2143861251406875,1624250345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3930123192845452,92,518441976690592,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625]⟩,⟨3536379000,1504544229275363,114,199327882700893,[658642419887726,1454871548397101,532048986643976,662511734712101,368869942958351,1893107349683351]⟩,⟨130977000,2003273701295568,1,696145578906050,[]⟩,⟨1178793000,3343691847164416,0,857493845024037,[1649818022937162,1419350243430912]⟩,⟨196465500,3640940043033654,1,584627563940561,[]⟩,⟨196465500,1987730116868827,0,27348456035286,[]⟩,⟨1768189500,3930389948480687,85,642924990046876,[360295336491288,859730297488788,47027075093163,1905324624793788,1796991240857538,792644797943163]⟩,⟨1768189500,255072536219513,6,581470948114024,[1512489023661593,981655193149718,1877472286062218,959405297466593,1007001057443468,2087126682263468]⟩,⟨589396500,2440129739467836,3,1734308539907150,[2097048185339756]⟩,⟨589396500,2379831323127100,2,129593384520249,[2074650541852668]⟩,⟨196465500,97354740093625,0,390059753069492,[]⟩,⟨196465500,379636564311858,1,1998937415533266,[]⟩,⟨353637900,591200508680608,1,1197536285050864,[]⟩,⟨1768189500,4093047636696455,67,1107161583639022,[1844937683237804,374652045173429,1362125871372179,1544324093085929,1915816038917804,1497780949680929]⟩,⟨589396500,84951760609872,2,1726581446013578,[1617630090599477]⟩,⟨196465500,1334729859739955,1,1336405414148298,[]⟩,⟨130977000,2646733640897701,1,901248522663203,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_53_0 : Correct (atWord R22_53 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_53_1 : Correct (atWord R22_53 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_53_2 : Correct (atWord R22_53 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_53_3 : Correct (atWord R22_53 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_53_4 : Correct (atWord R22_53 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_53_5 : Correct (atWord R22_53 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_6 : Correct (atWord R22_53 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_53_7 : Correct (atWord R22_53 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_53_8 : Correct (atWord R22_53 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_53_9 : Correct (atWord R22_53 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_53_10 : Correct (atWord R22_53 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_53_11 : Correct (atWord R22_53 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_12 : Correct (atWord R22_53 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_13 : Correct (atWord R22_53 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_53_14 : Correct (atWord R22_53 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_53_15 : Correct (atWord R22_53 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_53_16 : Correct (atWord R22_53 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_17 : Correct (atWord R22_53 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_18 : Correct (atWord R22_53 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_19 : Correct (atWord R22_53 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_20 : Correct (atWord R22_53 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_21 : Correct (atWord R22_53 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_53_22 : Correct (atWord R22_53 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_53 : wt ((2^1624250345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 1624250345 (R22_53.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_53_0 (.step W22_53_1 (.step W22_53_2 (.step W22_53_3 (.step W22_53_4 (.step W22_53_5 (.step W22_53_6 (.step W22_53_7 (.step W22_53_8 (.step W22_53_9 (.step W22_53_10 (.step W22_53_11 (.step W22_53_12 (.step W22_53_13 (.step W22_53_14 (.step W22_53_15 (.step W22_53_16 (.step W22_53_17 (.step W22_53_18 (.step W22_53_19 (.step W22_53_20 (.step W22_53_21 (.step W22_53_22 (.nil _))))))))))))))))))))))))
private def R22_75 : RowInfo := ⟨2143861251406875,2297846345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,4134300454884203,988,620530607709967,[1060286469556875,306139762025625,574816136895000,722764633655625,2082900355758750,517929848060625,286868892750000,1036137506126250,1601265442651875]⟩,⟨3536379000,1708721491314113,432,301416513720268,[148199264790851,1863226072474601,634137617663351,152068579615226,777224467035851,1995195980702726,1866834561919601,1309981057026476,842910522628976]⟩,⟨130977000,1799096439256818,0,594056947886675,[]⟩,⟨1178793000,4160400895319416,0,1265848369101537,[]⟩,⟨196465500,3436762780994905,1,482538932921186,[]⟩,⟨196465500,1579375592791327,0,1967032445403411,[]⟩,⟨1768189500,3317858162364437,17,336659096988751,[126091824056251,1572644864475001,1057663218326251,152350575950626]⟩,⟨1768189500,1888490632529513,27,1398179996269024,[516232727250274,792514670632774,443773574550274,788933608828399]⟩,⟨589396500,3869370573739086,0,305067705635900,[]⟩,⟨589396500,3400717633320850,1,640036539617124,[]⟩,⟨196465500,3976722718829875,0,185882491030742,[]⟩,⟨196465500,787991088389359,1,59253426165141,[]⟩,⟨353637900,999555032758108,0,1401713547089614,[]⟩,⟨1768189500,2255452278347704,25,188363904464647,[342691178444647,2101611414333397,835893735537772,1468829973475897]⟩,⟨589396500,3147610691191123,1,1114049659897328,[]⟩,⟨196465500,3784857004204955,0,417607734973923,[]⟩,⟨130977000,3259265427013951,1,1207514415721328,[]⟩,⟨1746360,3171915747188999,1,237308730791175,[]⟩,⟨83160,1943584253730000,1,1677776676077249,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_75_0 : Correct (atWord R22_75 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W22_75_1 : Correct (atWord R22_75 1) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))











private theorem W22_75_2 : Correct (atWord R22_75 2) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_75_3 : Correct (atWord R22_75 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_4 : Correct (atWord R22_75 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_5 : Correct (atWord R22_75 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_6 : Correct (atWord R22_75 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_75_7 : Correct (atWord R22_75 7) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W22_75_8 : Correct (atWord R22_75 8) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_75_9 : Correct (atWord R22_75 9) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_10 : Correct (atWord R22_75 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_11 : Correct (atWord R22_75 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_12 : Correct (atWord R22_75 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_13 : Correct (atWord R22_75 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W22_75_14 : Correct (atWord R22_75 14) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_75_15 : Correct (atWord R22_75 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_16 : Correct (atWord R22_75 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_17 : Correct (atWord R22_75 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_18 : Correct (atWord R22_75 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_19 : Correct (atWord R22_75 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_20 : Correct (atWord R22_75 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_21 : Correct (atWord R22_75 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_75_22 : Correct (atWord R22_75 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_75 : wt ((2^2297846345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 2297846345 (R22_75.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_75_0 (.step W22_75_1 (.step W22_75_2 (.step W22_75_3 (.step W22_75_4 (.step W22_75_5 (.step W22_75_6 (.step W22_75_7 (.step W22_75_8 (.step W22_75_9 (.step W22_75_10 (.step W22_75_11 (.step W22_75_12 (.step W22_75_13 (.step W22_75_14 (.step W22_75_15 (.step W22_75_16 (.step W22_75_17 (.step W22_75_18 (.step W22_75_19 (.step W22_75_20 (.step W22_75_21 (.step W22_75_22 (.nil _))))))))))))))))))))))))
private def R22_132 : RowInfo := ⟨2143861251406875,4043072345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,180686199042953,5031,787584731196217,[352341862104967,1261513353849967,1130918723447467,1832527318854967,1874578782450592,1507353577868092,402954621176842,1700652971016217,734213399432467,1663573236683092,2139723286449967,1841321594124967]⟩,⟨3536379000,1653036783485362,6010,273574159805893,[1762271686385893,721633897164643,576356109275893,1991959452193393,1727070802762768,1438270658396518,991741235070268,1412652288352768,243222011104018,1323384963110893,2026716274513393,769086524653393]⟩,⟨130977000,3413952966290569,0,1401485211403550,[]⟩,⟨1178793000,1598904335196917,1,2128961340447162,[164892480837162,853222380505287]⟩,⟨196465500,3882240443624905,1,705277764236186,[]⟩,⟨196465500,3249916827653827,0,658441811427786,[]⟩,⟨1768189500,756361602241936,1,1199772068334376,[1297654584941913,265760080648788]⟩,⟨1768189500,1053220015098262,1,980544687553399,[1456804315832843,1844768164495343]⟩,⟨589396500,751026935329086,1,889757137837775,[1271058352546631,1853838048884756]⟩,⟨589396500,3122294094177101,3,500824770045249,[1230099139783293,175543523651418]⟩,⟨196465500,3308506224884875,1,1995635495465117,[]⟩,⟨196465500,3015379401539358,1,1172947582740141,[]⟩,⟨353637900,888185617100609,1,1346028839260864,[]⟩,⟨1768189500,3925993513210205,6,1023634521895897,[1687164344389679,1748208171615929]⟩,⟨589396500,1142961209356122,5,111724918979828,[1840368921914477,93526983417602]⟩,⟨196465500,4286019374663705,1,668188920203298,[]⟩,⟨130977000,4261590167931450,1,1708676786180078,[]⟩,⟨1746360,53572108778999,0,821998162993050,[]⟩,⟨83160,3502756072935000,0,313501334272874,[]⟩,⟨3960,3118343638409999,1,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_132_0 : Correct (atWord R22_132 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))














private theorem W22_132_1 : Correct (atWord R22_132 1) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))














private theorem W22_132_2 : Correct (atWord R22_132 2) := valid_of_gate _ 13 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_132_3 : Correct (atWord R22_132 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_132_4 : Correct (atWord R22_132 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_132_5 : Correct (atWord R22_132 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_6 : Correct (atWord R22_132 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_132_7 : Correct (atWord R22_132 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_132_8 : Correct (atWord R22_132 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_132_9 : Correct (atWord R22_132 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_132_10 : Correct (atWord R22_132 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_132_11 : Correct (atWord R22_132 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_12 : Correct (atWord R22_132 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_13 : Correct (atWord R22_132 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_132_14 : Correct (atWord R22_132 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_132_15 : Correct (atWord R22_132 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_132_16 : Correct (atWord R22_132 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_17 : Correct (atWord R22_132 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_18 : Correct (atWord R22_132 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_19 : Correct (atWord R22_132 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_20 : Correct (atWord R22_132 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_21 : Correct (atWord R22_132 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_132_22 : Correct (atWord R22_132 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_132 : wt ((2^4043072345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4043072345 (R22_132.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_132_0 (.step W22_132_1 (.step W22_132_2 (.step W22_132_3 (.step W22_132_4 (.step W22_132_5 (.step W22_132_6 (.step W22_132_7 (.step W22_132_8 (.step W22_132_9 (.step W22_132_10 (.step W22_132_11 (.step W22_132_12 (.step W22_132_13 (.step W22_132_14 (.step W22_132_15 (.step W22_132_16 (.step W22_132_17 (.step W22_132_18 (.step W22_132_19 (.step W22_132_20 (.step W22_132_21 (.step W22_132_22 (.nil _))))))))))))))))))))))))
private def R22_133 : RowInfo := ⟨2143861251406875,4073690345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,1164449370684203,2607,1279466317016842,[231691661809342,2059660832728717,1622800309268092,1711877118559342,528865009922467,1999235163688717,282304420881217,354939198488092,1226094985253092,1542923036387467,794009513921842]⟩,⟨3536379000,298042226319113,1099,1739938132629643,[472242621686518,350402511639643,2042720082099643,701930387494018,1355839417237768,760773379813393,1845573421777768,1041420902827768,1709585983927768,33355898411518,1655484888988393]⟩,⟨130977000,1260810930245569,0,324914193381050,[]⟩,⟨1178793000,3584992247755666,0,978144045319662,[851670544058412,927468657610287]⟩,⟨196465500,3288270226784905,1,408292655816186,[]⟩,⟨196465500,2451769348775077,0,259368071988411,[]⟩,⟨1768189500,1313208680529437,1,1478195607478126,[2123644417735038,1398015806500038]⟩,⟨1768189500,737673337402013,3,822771348705274,[1428961961918468,1204394024464718]⟩,⟨589396500,621095950395336,2,824791645370900,[500753227582256,2002330603094756]⟩,⟨589396500,635043811159600,4,1401060879943374,[1165133647316418,110578031184543]⟩,⟨196465500,1340979881602375,1,1011872323823867,[]⟩,⟨196465500,1474769151610608,0,402642457775766,[]⟩,⟨353637900,2465919005581859,0,2134895533501489,[]⟩,⟨1768189500,1698605200060205,2,2053801616727772,[1250967466397804,1005745400565929]⟩,⟨589396500,3815827185136122,5,1448157906869828,[1951738337571977,511162292133227]⟩,⟨196465500,3617802880718705,1,334080673230798,[]⟩,⟨130977000,2925157180041451,1,1040460292235078,[]⟩,⟨1746360,2782122792387749,1,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_133_0 : Correct (atWord R22_133 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))













private theorem W22_133_1 : Correct (atWord R22_133 1) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))













private theorem W22_133_2 : Correct (atWord R22_133 2) := valid_of_gate _ 12 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_133_3 : Correct (atWord R22_133 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_133_4 : Correct (atWord R22_133 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_133_5 : Correct (atWord R22_133 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_6 : Correct (atWord R22_133 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_133_7 : Correct (atWord R22_133 7) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_133_8 : Correct (atWord R22_133 8) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_133_9 : Correct (atWord R22_133 9) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_133_10 : Correct (atWord R22_133 10) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_133_11 : Correct (atWord R22_133 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_12 : Correct (atWord R22_133 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_13 : Correct (atWord R22_133 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_133_14 : Correct (atWord R22_133 14) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))




private theorem W22_133_15 : Correct (atWord R22_133 15) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_133_16 : Correct (atWord R22_133 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_17 : Correct (atWord R22_133 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_18 : Correct (atWord R22_133 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_19 : Correct (atWord R22_133 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_20 : Correct (atWord R22_133 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_21 : Correct (atWord R22_133 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_133_22 : Correct (atWord R22_133 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_133 : wt ((2^4073690345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 4073690345 (R22_133.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_133_0 (.step W22_133_1 (.step W22_133_2 (.step W22_133_3 (.step W22_133_4 (.step W22_133_5 (.step W22_133_6 (.step W22_133_7 (.step W22_133_8 (.step W22_133_9 (.step W22_133_10 (.step W22_133_11 (.step W22_133_12 (.step W22_133_13 (.step W22_133_14 (.step W22_133_15 (.step W22_133_16 (.step W22_133_17 (.step W22_133_18 (.step W22_133_19 (.step W22_133_20 (.step W22_133_21 (.step W22_133_22 (.nil _))))))))))))))))))))))))
private def R22_166 : RowInfo := ⟨2143861251406875,5084084345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,3614576515149202,18,360668637842467,[537957554867467,528331367438092,704002630093717,2018143011617467,1141396796038717,1080437484514342,588570313939342]⟩,⟨3536379000,2748169370784112,159,821140453455268,[778508514744643,962934297755893,1123922402925268,1008196280552143,1968371203354018,1985836952045893,7978063429018]⟩,⟨130977000,3098406288594318,1,1243711872555425,[]⟩,⟨1178793000,522333317174417,1,1590675831435912,[1262852898150909]⟩,⟨196465500,838143082319905,0,1327090334990561,[]⟩,⟨196465500,1839237562658826,0,2096963430337161,[]⟩,⟨1768189500,2538272252761936,7,2090727393594376,[1511112631618788,172952234267538,2116642049395038,912280668514413,1110213177636288,718398520838163]⟩,⟨1768189500,3187800481867013,111,2047834920937774,[510164282744093,1510659917522843,1181413438202843,2100941807955968,1536005781816593,1391067834404093]⟩,⟨589396500,621095950395337,0,824791645370900,[807019120640381]⟩,⟨589396500,22512025043351,0,1094794986885249,[1165133647316418]⟩,⟨196465500,728448095486124,0,705606430765742,[]⟩,⟨196465500,2087300937726859,1,708908350833891,[]⟩,⟨353637900,3078450791698109,0,297300175152739,[]⟩,⟨1768189500,1086073413943955,106,1747535723669647,[1863499252514054,86947721391554,461889761474054,1562885662362179,1628111715135929,597544839782804]⟩,⟨589396500,1978231826787372,1,529360227695453,[1339206551455727]⟩,⟨196465500,3005271094602455,0,27814780172673,[]⟩,⟨130977000,1700093607808950,1,427928506118828,[]⟩,⟨1746360,2782122792387749,0,42412253390550,[]⟩,⟨83160,4282341982537501,0,703294289074124,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_166_0 : Correct (atWord R22_166 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W22_166_1 : Correct (atWord R22_166 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W22_166_2 : Correct (atWord R22_166 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_166_3 : Correct (atWord R22_166 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W22_166_4 : Correct (atWord R22_166 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_166_5 : Correct (atWord R22_166 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_6 : Correct (atWord R22_166 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_166_7 : Correct (atWord R22_166 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_166_8 : Correct (atWord R22_166 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_166_9 : Correct (atWord R22_166 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_166_10 : Correct (atWord R22_166 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_166_11 : Correct (atWord R22_166 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_12 : Correct (atWord R22_166 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_13 : Correct (atWord R22_166 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_166_14 : Correct (atWord R22_166 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_166_15 : Correct (atWord R22_166 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_166_16 : Correct (atWord R22_166 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_17 : Correct (atWord R22_166 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_18 : Correct (atWord R22_166 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_19 : Correct (atWord R22_166 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_20 : Correct (atWord R22_166 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_21 : Correct (atWord R22_166 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_166_22 : Correct (atWord R22_166 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_166 : wt ((2^5084084345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5084084345 (R22_166.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_166_0 (.step W22_166_1 (.step W22_166_2 (.step W22_166_3 (.step W22_166_4 (.step W22_166_5 (.step W22_166_6 (.step W22_166_7 (.step W22_166_8 (.step W22_166_9 (.step W22_166_10 (.step W22_166_11 (.step W22_166_12 (.step W22_166_13 (.step W22_166_14 (.step W22_166_15 (.step W22_166_16 (.step W22_166_17 (.step W22_166_18 (.step W22_166_19 (.step W22_166_20 (.step W22_166_21 (.step W22_166_22 (.nil _))))))))))))))))))))))))
private def R22_178 : RowInfo := ⟨2143861251406875,5451500345,word22.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,2556567066402952,111,1975525164876217,[1234016402726842,1530656108355592,174997905720592,570340608069967,2143721536956217,551432760141217]⟩,⟨3536379000,3639124696044112,50,1266618116085268,[305188498200268,795880174269643,1569400065555268,534876264007768,1801317079867768,287453363269018]⟩,⟨130977000,2987036872936818,0,1188027164726675,[]⟩,⟨1178793000,2916775753810667,2,644035798347162,[2125965869496534,154739185641534]⟩,⟨196465500,2285945485867405,1,2050991536764311,[]⟩,⟨196465500,836912821741326,0,1595801059878411,[]⟩,⟨1768189500,644992186584436,91,1144087360505626,[1546051873689376,2073807234933751,1865091481843126,1572310625583751,596391645909376,1957112887569376]⟩,⟨1768189500,3688962852325762,78,154554854760274,[497671157974024,1080218994414649,1344009684448399,770372039552149,1917754074671524,377397734394649]⟩,⟨589396500,3349646634004086,2,45205735768400,[2013023616725900]⟩,⟨589396500,189566148529601,1,1178322048628374,[1350582403233999]⟩,⟨196465500,2844466992978625,0,1763615879511992,[]⟩,⟨196465500,750867949836858,0,40691856888891,[]⟩,⟨353637900,572638939404358,1,1188255500412739,[]⟩,⟨1768189500,83748673026455,36,1246373353210897,[1094434734132772,96961932498397,1893903184284022,76712277757147,1005293327094022,385565238794647]⟩,⟨589396500,4038566016451123,1,1559527322527328,[128900526185453]⟩,⟨196465500,3562118172889954,0,306238319316423,[]⟩,⟨130977000,2813787764383950,1,984775584406328,[]⟩,⟨1746360,1222950973182748,1,1406687595194925,[]⟩,⟨83160,774205389326251,1,1093087243875374,[]⟩,⟨3960,3118343638409999,0,21501586181250,[]⟩,⟨10,0,1,584689432201874,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W22_178_0 : Correct (atWord R22_178 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_178_1 : Correct (atWord R22_178 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_178_2 : Correct (atWord R22_178 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_178_3 : Correct (atWord R22_178 3) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W22_178_4 : Correct (atWord R22_178 4) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W22_178_5 : Correct (atWord R22_178 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_6 : Correct (atWord R22_178 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_178_7 : Correct (atWord R22_178 7) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W22_178_8 : Correct (atWord R22_178 8) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_178_9 : Correct (atWord R22_178 9) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W22_178_10 : Correct (atWord R22_178 10) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_178_11 : Correct (atWord R22_178 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_12 : Correct (atWord R22_178 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_13 : Correct (atWord R22_178 13) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W22_178_14 : Correct (atWord R22_178 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W22_178_15 : Correct (atWord R22_178 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W22_178_16 : Correct (atWord R22_178 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_17 : Correct (atWord R22_178 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_18 : Correct (atWord R22_178 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_19 : Correct (atWord R22_178 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_20 : Correct (atWord R22_178 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_21 : Correct (atWord R22_178 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W22_178_22 : Correct (atWord R22_178 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c22_178 : wt ((2^5451500345).descFactorial 22/2143861251406875)%2=0 := by
  apply cert22 5451500345 (R22_178.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W22_178_0 (.step W22_178_1 (.step W22_178_2 (.step W22_178_3 (.step W22_178_4 (.step W22_178_5 (.step W22_178_6 (.step W22_178_7 (.step W22_178_8 (.step W22_178_9 (.step W22_178_10 (.step W22_178_11 (.step W22_178_12 (.step W22_178_13 (.step W22_178_14 (.step W22_178_15 (.step W22_178_16 (.step W22_178_17 (.step W22_178_18 (.step W22_178_19 (.step W22_178_20 (.step W22_178_21 (.step W22_178_22 (.nil _))))))))))))))))))))))))
private def R23_61 : RowInfo := ⟨49308808782358125,1869194345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,80403788610995409,181,21604384674510592,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000]⟩,⟨3536379000,69789637042771668,197,6139390884163472,[12812779761188329,24687450380338954,6828175421367079,35249158225688329,12382911981060829,35167067155645204,48697491759323329]⟩,⟨707275800,18648306317587560,2,21183434989661404,[12654238126502709]⟩,⟨235758600,6807849335138171,1,45756021841245915,[]⟩,⟨1178793000,34562792861427708,2,8234964684534872,[4369832691587372]⟩,⟨196465500,71493297536703439,1,31954608712934172,[]⟩,⟨353637900,19374610230051471,2,8189787869544334,[12069156883676209]⟩,⟨353637900,19067714604534420,3,34790009131713980,[32108958112989605]⟩,⟨1768189500,12735798812384779,39,39772805144409247,[35417127926896747,48241206502646122,43202119344596122,26532640268600497,8507324947152997,45759467947154872]⟩,⟨196465500,67435335715005959,0,8480817328207302,[]⟩,⟨117879300,9588214459762381,1,26318718456449639,[]⟩,⟨39293100,14906121492324631,0,6039489955854420,[]⟩,⟨1768189500,53046897042814689,73,4775653629071512,[4040024113963387,34430469677889637,39490306476320887,11039810571377137,39126721682083387,415840764789637]⟩,⟨1768189500,8590196273226828,28,43541258265664367,[8778390369836867,18956768918657492,15732124194195617,34663757164624367,48538983030107492,43538873003409992]⟩,⟨353637900,74753269510730340,3,44719680724828219,[4367010306183844]⟩,⟨117879300,38222347775132771,1,21319394451578310,[]⟩,⟨392931000,11593755712798668,1,31389232681221272,[47105841638155760]⟩,⟨130977000,13324596861144598,1,29607280598901312,[]⟩,⟨1746360,58454355171177001,0,14582356996929524,[]⟩,⟨83160,16099882592928749,1,23138529751874250,[]⟩,⟨3960,90042172559088751,0,10830960793248749,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_61_0 : Correct (atWord R23_61 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W23_61_1 : Correct (atWord R23_61 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W23_61_2 : Correct (atWord R23_61 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_61_3 : Correct (atWord R23_61 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_61_4 : Correct (atWord R23_61 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_61_5 : Correct (atWord R23_61 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_61_6 : Correct (atWord R23_61 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_61_7 : Correct (atWord R23_61 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_61_8 : Correct (atWord R23_61 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W23_61_9 : Correct (atWord R23_61 9) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_61_10 : Correct (atWord R23_61 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_11 : Correct (atWord R23_61 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_12 : Correct (atWord R23_61 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_61_13 : Correct (atWord R23_61 13) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_61_14 : Correct (atWord R23_61 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_61_15 : Correct (atWord R23_61 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_61_16 : Correct (atWord R23_61 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_61_17 : Correct (atWord R23_61 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_61_18 : Correct (atWord R23_61 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_19 : Correct (atWord R23_61 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_20 : Correct (atWord R23_61 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_21 : Correct (atWord R23_61 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_22 : Correct (atWord R23_61 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_61_23 : Correct (atWord R23_61 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_61 : wt ((2^1869194345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 1869194345 (R23_61.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_61_0 (.step W23_61_1 (.step W23_61_2 (.step W23_61_3 (.step W23_61_4 (.step W23_61_5 (.step W23_61_6 (.step W23_61_7 (.step W23_61_8 (.step W23_61_9 (.step W23_61_10 (.step W23_61_11 (.step W23_61_12 (.step W23_61_13 (.step W23_61_14 (.step W23_61_15 (.step W23_61_16 (.step W23_61_17 (.step W23_61_18 (.step W23_61_19 (.step W23_61_20 (.step W23_61_21 (.step W23_61_22 (.step W23_61_23 (.nil _)))))))))))))))))))))))))
private def R23_62 : RowInfo := ⟨49308808782358125,1899812345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,68524384274195409,181,9233098751889967,[7491870223777500,8881584767653125,9150261142522500,28592960901945000,42816264132489375,21956542362129375,17437758904005000]⟩,⟨3536379000,29640962698242919,78,24654556237222847,[16979852063706454,16910152853590204,26614808269849579,17977618014137704,38907394476822079,9932613724583329,44289119056213954]⟩,⟨707275800,89182269567337560,1,11429330334992029,[37600987233782709]⟩,⟨235758600,90464842063196921,1,27556403165882790,[]⟩,⟨1178793000,58878448613315209,1,9673486303444247,[15302596995298622]⟩,⟨196465500,62323882314235939,0,8075149839038547,[]⟩,⟨353637900,7476644323975221,0,34398723687609334,[]⟩,⟨353637900,57954202238278170,1,26363056680296480,[]⟩,⟨1768189500,92439177284602278,63,4589350581277372,[24428678915356747,4176041040828622,33744999798346747,43414387525349872,48052748290203622,40590070903719247]⟩,⟨196465500,12066174563952209,1,6522571769562927,[]⟩,⟨117879300,6599801806286131,0,24824512129711514,[]⟩,⟨39293100,95240593319934631,0,39775142115438795,[]⟩,⟨1768189500,75654888421287188,14,5360343061273387,[28207187311640887,30727436607277762,1485493383199012,18056083757799637,33279827360064637,5288252699805262]⟩,⟨1768189500,44543955961323078,59,16497051830168117,[39924703615384367,48571752698914367,33709004038243742,3638094119372492,39564464285040617,44364862836203117]⟩,⟨353637900,19235615805466590,1,6241547615161969,[]⟩,⟨117879300,4477414830910271,1,43036430504790810,[]⟩,⟨392931000,46396698105767418,2,29495952615043772,[47077999284241385]⟩,⟨130977000,32591505769892098,0,22089845042020062,[]⟩,⟨1746360,84960276097662000,1,49273929974240774,[]⟩,⟨83160,84703442637948749,0,31713974757501750,[]⟩,⟨3960,21438612514068750,1,2255515787621249,[]⟩,⟨11,0,1,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_62_0 : Correct (atWord R23_62 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))









private theorem W23_62_1 : Correct (atWord R23_62 1) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))









private theorem W23_62_2 : Correct (atWord R23_62 2) := valid_of_gate _ 8 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_62_3 : Correct (atWord R23_62 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_62_4 : Correct (atWord R23_62 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_62_5 : Correct (atWord R23_62 5) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_62_6 : Correct (atWord R23_62 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_7 : Correct (atWord R23_62 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_8 : Correct (atWord R23_62 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_62_9 : Correct (atWord R23_62 9) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_62_10 : Correct (atWord R23_62 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_11 : Correct (atWord R23_62 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_12 : Correct (atWord R23_62 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_62_13 : Correct (atWord R23_62 13) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_62_14 : Correct (atWord R23_62 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_62_15 : Correct (atWord R23_62 15) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_16 : Correct (atWord R23_62 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_62_17 : Correct (atWord R23_62 17) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_62_18 : Correct (atWord R23_62 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_19 : Correct (atWord R23_62 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_20 : Correct (atWord R23_62 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_21 : Correct (atWord R23_62 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_22 : Correct (atWord R23_62 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_62_23 : Correct (atWord R23_62 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_62 : wt ((2^1899812345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 1899812345 (R23_62.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_62_0 (.step W23_62_1 (.step W23_62_2 (.step W23_62_3 (.step W23_62_4 (.step W23_62_5 (.step W23_62_6 (.step W23_62_7 (.step W23_62_8 (.step W23_62_9 (.step W23_62_10 (.step W23_62_11 (.step W23_62_12 (.step W23_62_13 (.step W23_62_14 (.step W23_62_15 (.step W23_62_16 (.step W23_62_17 (.step W23_62_18 (.step W23_62_19 (.step W23_62_20 (.step W23_62_21 (.step W23_62_22 (.step W23_62_23 (.nil _)))))))))))))))))))))))))
private def R23_176 : RowInfo := ⟨49308808782358125,5390264345,word23.reverse,[⟨1,0,0,0,[]⟩,⟨3536379000,56329433259699158,54,11711068250269342,[35777096825828092,32092279921701217,3478957236893092,9387086014288717,45568512858743092,1711530839906842]⟩,⟨3536379000,53418332941119169,36,10816906341778472,[39031836999620972,24421010146230347,46443565489858472,19560612225369722,14082868874021597,24016884481877222]⟩,⟨707275800,73423497251801311,2,24988556691292654,[16922251843578904]⟩,⟨235758600,78603999295673170,0,25913704284934665,[]⟩,⟨1178793000,43843577499552709,5,47177137026107372,[45967454222289710,25448174901165335]⟩,⟨196465500,28913057616985938,1,25671517512923547,[]⟩,⟨353637900,14604286926055221,1,12236209971766834,[32960203104095584]⟩,⟨353637900,23206944553138171,0,11133289089133355,[39691359162337730]⟩,⟨1768189500,41487669621296029,91,41285573040423622,[17328878667191122,48835176719486122,8269245966693622,47033893534218622,26252185175247997,12970455820659247]⟩,⟨196465500,50098830010988458,1,46977512007149802,[]⟩,⟨117879300,60391229568858631,1,2411417228639639,[]⟩,⟨39293100,43342445623539631,1,22401513272868795,[]⟩,⟨1768189500,54606068862019688,103,18418407047115262,[9107332526379637,13771443073423387,40269892385923387,26826425240827762,1316805066362137,48360374205343387]⟩,⟨1768189500,31346680205909328,110,31337026466529992,[14643846261131867,43810710179556242,27110366160536867,12659016787629992,39091144268496242,1320583684579367]⟩,⟨353637900,18901507558494090,1,10362215994489469,[9517845780343219]⟩,⟨117879300,76533426761312771,1,25467905184820185,[]⟩,⟨392931000,94953763332437418,1,38767456468530647,[]⟩,⟨130977000,42280644932094599,0,1208079606238812,[]⟩,⟨1746360,19475059691052001,0,18675183022342649,[]⟩,⟨83160,50401662615438748,0,27426252254688000,[]⟩,⟨3960,30014057519696251,0,27981850804503749,[]⟩,⟨11,0,0,10719306257034375,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W23_176_0 : Correct (atWord R23_176 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_176_1 : Correct (atWord R23_176 1) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_176_2 : Correct (atWord R23_176 2) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_176_3 : Correct (atWord R23_176 3) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_176_4 : Correct (atWord R23_176 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))




private theorem W23_176_5 : Correct (atWord R23_176 5) := valid_of_gate _ 3 (by decide) (by decide +kernel) (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_176_6 : Correct (atWord R23_176 6) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))



private theorem W23_176_7 : Correct (atWord R23_176 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))



private theorem W23_176_8 : Correct (atWord R23_176 8) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))








private theorem W23_176_9 : Correct (atWord R23_176 9) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W23_176_10 : Correct (atWord R23_176 10) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_11 : Correct (atWord R23_176 11) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_12 : Correct (atWord R23_176 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))








private theorem W23_176_13 : Correct (atWord R23_176 13) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))








private theorem W23_176_14 : Correct (atWord R23_176 14) := valid_of_gate _ 7 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W23_176_15 : Correct (atWord R23_176 15) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W23_176_16 : Correct (atWord R23_176 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_17 : Correct (atWord R23_176 17) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_18 : Correct (atWord R23_176 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_19 : Correct (atWord R23_176 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_20 : Correct (atWord R23_176 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_21 : Correct (atWord R23_176 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_22 : Correct (atWord R23_176 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W23_176_23 : Correct (atWord R23_176 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c23_176 : wt ((2^5390264345).descFactorial 23/49308808782358125)%2=0 := by
  apply cert23 5390264345 (R23_176.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W23_176_0 (.step W23_176_1 (.step W23_176_2 (.step W23_176_3 (.step W23_176_4 (.step W23_176_5 (.step W23_176_6 (.step W23_176_7 (.step W23_176_8 (.step W23_176_9 (.step W23_176_10 (.step W23_176_11 (.step W23_176_12 (.step W23_176_13 (.step W23_176_14 (.step W23_176_15 (.step W23_176_16 (.step W23_176_17 (.step W23_176_18 (.step W23_176_19 (.step W23_176_20 (.step W23_176_21 (.step W23_176_22 (.step W23_176_23 (.nil _)))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G1622 (r : ℕ) (hr : r ∈ ([1624250345, 2297846345, 4043072345, 4073690345, 5084084345, 5451500345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c22_53
  · exact c22_75
  · exact c22_132
  · exact c22_133
  · exact c22_166
  · exact c22_178

set_option maxRecDepth 8192 in
theorem finite_G1623 (r : ℕ) (hr : r ∈ ([1869194345, 1899812345, 5390264345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact c23_61
  · exact c23_62
  · exact c23_176

end PascalCertified16
