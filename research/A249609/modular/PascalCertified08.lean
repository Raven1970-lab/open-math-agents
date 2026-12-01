import PascalCertCommon

namespace PascalCertified08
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
private def R24_38 : RowInfo := ⟨147926426347074375,1164980345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,199272078256100363,19,138922783285048717,[106109487788493750,107499202332369375,9150261142522500,127210578466661250]⟩,⟨10609137000,11638249440173534,10,89658814638757333,[6208174328027681,44309930119082681,18739769072824556,32119832515442681]⟩,⟨10609137000,159796214981991650,30,142131768327018423,[45098681328439267,30305894365577392,21321984498743017,18831610833148642]⟩,⟨424365480,278577482639785541,0,71810811490536725,[128737557560907700]⟩,⟨1178793000,18586145420843502,11,98079031673113202,[75345465792449645,9924575829532145,139735444876567145,67103662108585895]⟩,⟨3536379000,263337769157144904,26,48667366996750218,[83304845808514251,137348408429336751,115871507787285501,132257882852049876]⟩,⟨757795500,156753801713109850,1,35464629801264628,[99822446951381503]⟩,⟨212182740,162967119527050610,1,109024689467941150,[]⟩,⟨5304568500,226339099429136822,10,60914912450497707,[144938579855223430,142502211827262805,29772817735580305,44896981208859055]⟩,⟨5304568500,265261293124929814,12,59418344526891473,[33070423452420286,72550016160710911,113699690642760286,91116687556999036]⟩,⟨1768189500,5719415328615301,13,62434984458737318,[124982398584111782,127385471780296157,2353891163674907,5388323381009282]⟩,⟨70727580,57543118116462391,1,33955462886057700,[]⟩,⟨5304568500,23358337978961902,24,101766368576281102,[123398164400614320,92596138778946195,121361133028249320,70626763089861195]⟩,⟨757795500,209511061801084005,3,33200516902357693,[21176179822121443]⟩,⟨5304568500,278591252394695750,13,146542576040933403,[145808318191050127,48711634085268877,22739242522768252,21548339303630752]⟩,⟨212182740,134719786616043700,0,134358932977733000,[]⟩,⟨3536379000,247343292324148663,1,8432755455533267,[67775475337803725,93049486757163725,144996187276379975,88947640111563725]⟩,⟨1178793000,10279622328077734,23,1152280230064533,[11645628111726831,25406065357364331,6339161400081831,22612767414846831]⟩,⟨392931000,150245657756071201,1,42982396252645598,[105338780281126367]⟩,⟨5239080,31637332957418998,1,74029137030533925,[]⟩,⟨249480,264285630779073750,1,76782065642659124,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_38_0 : Correct (atWord R24_38 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_38_1 : Correct (atWord R24_38 1) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_2 : Correct (atWord R24_38 2) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_3 : Correct (atWord R24_38 3) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_38_4 : Correct (atWord R24_38 4) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_5 : Correct (atWord R24_38 5) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_6 : Correct (atWord R24_38 6) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_38_7 : Correct (atWord R24_38 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_38_8 : Correct (atWord R24_38 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_38_9 : Correct (atWord R24_38 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_10 : Correct (atWord R24_38 10) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_11 : Correct (atWord R24_38 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_38_12 : Correct (atWord R24_38 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_38_13 : Correct (atWord R24_38 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_38_14 : Correct (atWord R24_38 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_15 : Correct (atWord R24_38 15) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_38_16 : Correct (atWord R24_38 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_38_17 : Correct (atWord R24_38 17) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_38_18 : Correct (atWord R24_38 18) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_38_19 : Correct (atWord R24_38 19) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_38_20 : Correct (atWord R24_38 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_38_21 : Correct (atWord R24_38 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_38_22 : Correct (atWord R24_38 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_38_23 : Correct (atWord R24_38 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_38_24 : Correct (atWord R24_38 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_38 : wt ((2^1164980345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 1164980345 (R24_38.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_38_0 (.step W24_38_1 (.step W24_38_2 (.step W24_38_3 (.step W24_38_4 (.step W24_38_5 (.step W24_38_6 (.step W24_38_7 (.step W24_38_8 (.step W24_38_9 (.step W24_38_10 (.step W24_38_11 (.step W24_38_12 (.step W24_38_13 (.step W24_38_14 (.step W24_38_15 (.step W24_38_16 (.step W24_38_17 (.step W24_38_18 (.step W24_38_19 (.step W24_38_20 (.step W24_38_21 (.step W24_38_22 (.step W24_38_23 (.step W24_38_24 (.nil _))))))))))))))))))))))))))
private def R24_304 : RowInfo := ⟨147926426347074375,9309368345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,242279234269171613,138523428035,96110523749378092,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375,66975744686915625,147323536911148125,121457072039428125,4047013195665000,88014546901503750,88739651282782500,31296108097443750,111694990439505000,88263067288646250,95607090785270625,45368219643594375,16750043047237500,77366712257649375]⟩,⟨10609137000,78422775696121035,126809068824,33008905207642333,[100603034882397056,12216976840446431,1653844554036431,10746185493840806,141275151154890806,84897652216677056,47083288576746431,86006895910813931,75728628778727681,99383100021252056,140969553104633306,114245808532905806,56887813304869556,50688413143746431,106566456561364556,89610222637607681,55973840335791431,29818540448997056,115189280177893931,41905677658472681,77697625773692681,134347964476397681,38142761956302056,74854250064143306,23390078300385806,94691806161705806,116328749732620181,4382871508062056,73050179486912681,127834033931153306,112351102672605806,56473250061606431,45501425261592056,64952841957175181,13501003264752056,114441547734688931,41378114191836431]⟩,⟨10609137000,144724220729676650,18575572551,108869436183978423,[22750551919834267,87280631259026767,119030085168923017,41504567704088017,13629172742766142,73471870738444267,76198406484313642,144711455489181142,95116499307758017,103157655026164267,24933978707093017,114014751332910517,39507240275741767,16793172822006142,63752897754724267,50871936337836142,67365336298215517,42580798262430517,77131688704183642,6190514781656767,47008932105688642,37555285572293017,4961487322622392,128535939052699267,106342946052581767,135098504967006142,117429022366834267,109749969312221767,131811718298841142,121679446370910517,104252263638761767,85327178814958642,47003285737461142,73246396767407392,37051080041556142,28096041429634267,115258046794003642]⟩,⟨424365480,194771997357516791,1,4181733832519850,[]⟩,⟨1178793000,204127591906238503,1,94375998602501327,[]⟩,⟨3536379000,173295596598056155,224,74393702013632718,[137486066525888001,75761121570739251,2831550894923001,12786342205466751,40930076942359251,62763441723107376,92776313110686126,50661217261884876]⟩,⟨757795500,128428846997552351,0,34165319951927128,[]⟩,⟨212182740,172452081427214361,1,68746084138478650,[]⟩,⟨5304568500,285717559543860572,46,13425137457212082,[10399252737909582,102909916608163332,34889749511722707,36399769530159582,70274351918310207]⟩,⟨5304568500,154170301006573565,42,48893934747257723,[123411933627898973,73545043009408973,28433508529776473,99587968307743973,117523454092890848]⟩,⟨1768189500,292607030062335301,62,57952365478522943,[51241307104324193,105823830853470443,28574660109636068,70238583360407318,113808792361744193]⟩,⟨70727580,112503924743438640,0,145046455004413950,[]⟩,⟨5304568500,242551909562198153,41,121320981808810477,[39094359602826727,89997264719427352,127935020273594227,63566396915674852,141424494316921102]⟩,⟨757795500,42030022221480254,1,71660088442747693,[]⟩,⟨5304568500,182832116498522001,10,72936673075964028,[24506804267076528,118468640278189653,104130187023184653,99238287497230278,93219198337341528]⟩,⟨212182740,266469805338866201,0,103760186025834875,[]⟩,⟨3536379000,211092547527632413,183,61054804353702017,[95060982173891225,4566486017279975,5060516502731225,90506811930768725,40862503893523100,37574431573243100,32152132143614975,94079762112022475]⟩,⟨1178793000,289761170920573984,0,5829795687679533,[]⟩,⟨392931000,180649508230568701,0,13163235210349973,[]⟩,⟨5239080,102969443686047748,0,32516187344200800,[]⟩,⟨249480,45611783135572501,1,12466228100452874,[]⟩,⟨3960,98617617564716249,0,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_304_0 : Correct (atWord R24_304 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







































private theorem W24_304_1 : Correct (atWord R24_304 1) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







































private theorem W24_304_2 : Correct (atWord R24_304 2) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







































private theorem W24_304_3 : Correct (atWord R24_304 3) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_4 : Correct (atWord R24_304 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_5 : Correct (atWord R24_304 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W24_304_6 : Correct (atWord R24_304 6) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_7 : Correct (atWord R24_304 7) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_8 : Correct (atWord R24_304 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_304_9 : Correct (atWord R24_304 9) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_304_10 : Correct (atWord R24_304 10) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







private theorem W24_304_11 : Correct (atWord R24_304 11) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_12 : Correct (atWord R24_304 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_304_13 : Correct (atWord R24_304 13) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_14 : Correct (atWord R24_304 14) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







private theorem W24_304_15 : Correct (atWord R24_304 15) := valid_of_gate _ 6 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_16 : Correct (atWord R24_304 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))










private theorem W24_304_17 : Correct (atWord R24_304 17) := valid_of_gate _ 9 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_304_18 : Correct (atWord R24_304 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_19 : Correct (atWord R24_304 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_20 : Correct (atWord R24_304 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_21 : Correct (atWord R24_304 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_22 : Correct (atWord R24_304 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_23 : Correct (atWord R24_304 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_304_24 : Correct (atWord R24_304 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_304 : wt ((2^9309368345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 9309368345 (R24_304.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_304_0 (.step W24_304_1 (.step W24_304_2 (.step W24_304_3 (.step W24_304_4 (.step W24_304_5 (.step W24_304_6 (.step W24_304_7 (.step W24_304_8 (.step W24_304_9 (.step W24_304_10 (.step W24_304_11 (.step W24_304_12 (.step W24_304_13 (.step W24_304_14 (.step W24_304_15 (.step W24_304_16 (.step W24_304_17 (.step W24_304_18 (.step W24_304_19 (.step W24_304_20 (.step W24_304_21 (.step W24_304_22 (.step W24_304_23 (.step W24_304_24 (.nil _))))))))))))))))))))))))))
private def R24_310 : RowInfo := ⟨147926426347074375,9493076345,word24.reverse,[⟨1,0,0,0,[]⟩,⟨10609137000,3781630638635363,1084474563,111924980772743092,[106109487788493750,107499202332369375,9150261142522500,127210578466661250,92125072914847500,120574159926845625,116055376468721250,41769501282856875,95931160504554375,139546561665575625,69095948404580625,4656457207276875,18343662823550625,143204394605745000,78065574648311250,95945072845936875,146838584541371250,133558369515821250,64077752607433125,4002189055837500,19752327246526875,17815471054445625,112567438756245000,120177121303614375,66975744686915625,147323536911148125,121457072039428125,4047013195665000,88014546901503750,88739651282782500,31296108097443750,111694990439505000,88263067288646250,95607090785270625,45368219643594375,16750043047237500,77366712257649375]⟩,⟨10609137000,74803269687252285,196404601993,11904400940546083,[22700128629975806,100616450518587056,81784139119607681,87201289342714556,101042949748618931,74985774223159556,1338301095428306,122953699555189556,1500913243003931,8617026260389556,42853097910375806,78607595522505806,81890247119978306,4024627983253931,77359827305185181,133907407715378306,67194308963284556,26338246209700181,88739043959237681,136736735090833931,29196245254851431,120760895766182681,23636895566912681,142121377121273306,61255679623935806,86617523526537056,54964201705337681,100132726619597681,90702231868626431,143648490954518306,143785120241935181,29104216163775806,74179049793398306,134976362051828306,101900476942892681,46645415953185806,117833218040710181]⟩,⟨10609137000,88482665822639151,147636907207,145064496272665923,[8996429086133017,101090438800556767,46472910868061767,111361033675254892,130344320351826142,13777863946024267,36717948633729892,81342257980063642,86875162549103017,70108780929801142,128785958807711767,15731242015166767,32184701196261142,49897731626198017,49079977241848642,146454737325885517,113333062610848642,66497380274878642,140556570921129892,103610911128054892,77357097872357392,120274919051901142,12339711109931767,36684013489176142,118315158235763017,78160891212109267,128482436870841142,134585349003844267,113463607069268017,100574942103814267,32613887017074892,73410651339606142,45193532733026767,59492273933706142,50860887583086142,103465293475847392,37188086418096142]⟩,⟨424365480,121602291270539291,0,19049550822796100,[]⟩,⟨1178793000,124943937373756003,1,35489420073598202,[]⟩,⟨3536379000,287226508815678654,574,99201239351340843,[43685176188358626,72921201471473001,40418728679329251,2596040672805501,140995496910623001,113213787015954876,121175514103348626,118568718459045501,109072425177591126]⟩,⟨757795500,113282606468132351,0,7297448424555253,[122770783029841827]⟩,⟨212182740,169667846035776861,0,86648717705421775,[]⟩,⟨5304568500,156974515043790572,24,6937868995162707,[49851868234578957,47726371149872082,118444653608762082,50126050009946457]⟩,⟨5304568500,26708004786564815,18,43047040425238973,[78975536780556473,61266564933169598,112628786766846473,29425236443518973]⟩,⟨1768189500,223446622939027801,3,23372161916869193,[143455183268734193,7846587428784818,141920882895056693,14526033177742943]⟩,⟨70727580,247984818890787391,1,51997308222572700,[]⟩,⟨5304568500,19924447662855652,7,138638925943551727,[111540164488030477,137635532266922977,16621289323922977,45970029241789852]⟩,⟨757795500,289325809688959005,2,111697393371618943,[74945043375859076]⟩,⟨5304568500,200595538295893250,17,133271054008414653,[128024676120722778,76816478822284653,113011897921870278,48398149249581528]⟩,⟨212182740,110441254002708701,1,6451159095094250,[]⟩,⟨3536379000,21486117370738663,949,82020096851226392,[5102336676545600,90098197242239975,4225245885299975,84158755238291225,81373128838938725,49602328464253100,64393577976461225,102432468286334975,48114361303573100]⟩,⟨1178793000,14623029538720234,0,144818826428239533,[]⟩,⟨392931000,240621938562132450,0,62444201638793723,[]⟩,⟨5239080,136881430753756498,1,107356434666040800,[]⟩,⟨249480,187106625728426250,0,141097903184865374,[]⟩,⟨3960,98617617564716249,1,106768869488820000,[]⟩,⟨2,0,1,98617617564716249,[]⟩,⟨1,0,0,0,[]⟩]⟩


private theorem W24_310_0 : Correct (atWord R24_310 0) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))







































private theorem W24_310_1 : Correct (atWord R24_310 1) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







































private theorem W24_310_2 : Correct (atWord R24_310 2) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))







































private theorem W24_310_3 : Correct (atWord R24_310 3) := valid_of_gate _ 38 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_310_4 : Correct (atWord R24_310 4) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_5 : Correct (atWord R24_310 5) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W24_310_6 : Correct (atWord R24_310 6) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_310_7 : Correct (atWord R24_310 7) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))


private theorem W24_310_8 : Correct (atWord R24_310 8) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_310_9 : Correct (atWord R24_310 9) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_310_10 : Correct (atWord R24_310 10) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))






private theorem W24_310_11 : Correct (atWord R24_310 11) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_310_12 : Correct (atWord R24_310 12) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))






private theorem W24_310_13 : Correct (atWord R24_310 13) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))



private theorem W24_310_14 : Correct (atWord R24_310 14) := valid_of_gate _ 2 (by decide) (by decide +kernel) (.next (.next (.zero) (by decide +kernel)) (by decide +kernel))






private theorem W24_310_15 : Correct (atWord R24_310 15) := valid_of_gate _ 5 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_310_16 : Correct (atWord R24_310 16) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))











private theorem W24_310_17 : Correct (atWord R24_310 17) := valid_of_gate _ 10 (by decide) (by decide +kernel) (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.zero) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))


private theorem W24_310_18 : Correct (atWord R24_310 18) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_19 : Correct (atWord R24_310 19) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_20 : Correct (atWord R24_310 20) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_21 : Correct (atWord R24_310 21) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_22 : Correct (atWord R24_310 22) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_23 : Correct (atWord R24_310 23) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))


private theorem W24_310_24 : Correct (atWord R24_310 24) := valid_of_gate _ 1 (by decide) (by decide +kernel) (.next (.zero) (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem c24_310 : wt ((2^9493076345).descFactorial 24/147926426347074375)%2=0 := by
  apply cert24 9493076345 (R24_310.data.map (fun c => (c.ell,c.z))) (by decide)
  exact (.step W24_310_0 (.step W24_310_1 (.step W24_310_2 (.step W24_310_3 (.step W24_310_4 (.step W24_310_5 (.step W24_310_6 (.step W24_310_7 (.step W24_310_8 (.step W24_310_9 (.step W24_310_10 (.step W24_310_11 (.step W24_310_12 (.step W24_310_13 (.step W24_310_14 (.step W24_310_15 (.step W24_310_16 (.step W24_310_17 (.step W24_310_18 (.step W24_310_19 (.step W24_310_20 (.step W24_310_21 (.step W24_310_22 (.step W24_310_23 (.step W24_310_24 (.nil _))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem finite_G824 (r : ℕ) (hr : r ∈ ([1164980345, 9309368345, 9493076345] : List ℕ)) :
    (Nat.digits 2 ((2^r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact c24_38
  · exact c24_304
  · exact c24_310

end PascalCertified08
