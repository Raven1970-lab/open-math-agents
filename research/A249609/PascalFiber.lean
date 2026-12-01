import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Pointwise long division for a full fiber of residues. -/
namespace PascalFiber

def parity (n : ℕ) := (Nat.digits 2 n).count 1 % 2

/-- Splitting the divisor factors also splits the carry, including any input digit. -/
theorem split_step (D h X r s c : ℕ) (hD : 0 < D) (hh : 0 < h) :
    let n := X*r+c
    let z := n/D+X*s
    (X*(r+D*s)+c)/(D*h) = z/h ∧
    (X*(r+D*s)+c)%(D*h) = n%D + D*(z%h) := by
  dsimp only
  let n := X*r+c
  let z := n/D+X*s
  let low := n%D+D*(z%h)
  change (X*(r+D*s)+c)/(D*h)=z/h ∧ (X*(r+D*s)+c)%(D*h)=low
  have hlow : low < D*h := calc
    n%D + D*(z%h) < D + D*(z%h) := Nat.add_lt_add_right (Nat.mod_lt _ hD) _
    _ = D*(z%h+1) := by ring
    _ ≤ D*h := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.mod_lt _ hh))
  have decomp : X*(r+D*s)+c = low+(D*h)*(z/h) := calc
    _ = n + D*(X*s) := by dsimp only [n]; ring
    _ = n%D + D*z := by dsimp only [z]; rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
    _ = n%D + D*(z%h+h*(z/h)) := congrArg (fun a => n%D + D*a) (Nat.mod_add_div z h).symm
    _ = low+(D*h)*(z/h) := by dsimp only [low]; ring
  rw [decomp, Nat.add_mul_div_left _ _ (Nat.mul_pos hD hh), Nat.div_eq_of_lt hlow,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  exact ⟨rfl,rfl⟩

structure Block where
  width : ℕ
  digit : ℕ

def step (m : ℕ) (st : ℕ × ℕ) (b : Block) : ℕ × ℕ :=
  let n := 2^b.width*st.1+b.digit
  (n%m,(st.2+parity (n/m))%2)

/-- The action on the fiber is a rotation. The label is the parity associated with each start. -/
structure Action where
  shift : ℕ
  bits : ℕ → ℕ

def Action.follow (h : ℕ) (A B : Action) : Action :=
  ⟨A.shift+B.shift, fun s => (A.bits s+B.bits ((s+A.shift)%h))%2⟩

def summarize (D h : ℕ) (r : ℕ) : List Block → ℕ × Action
  | [] => (r,⟨0,fun _ => 0⟩)
  | b :: bs =>
    let n := 2^b.width*r+b.digit
    let u := n/D
    let A : Action := ⟨u, fun s => parity ((u+2^b.width*s)/h)⟩
    let out := summarize D h (n%D) bs
    (out.1,A.follow h out.2)

/-- One symbolic division modulo D and a table lookup describe all h pointwise divisions modulo D*h. -/
theorem fiber_step (D h r s p : ℕ) (b : Block) (hD : 0<D) (hh : 0<h)
    (hw : 2^b.width ≡ 1 [MOD h]) :
    let n := 2^b.width*r+b.digit
    let u := n/D
    step (D*h) (r+D*s,p) b =
      (n%D+D*((s+u)%h),(p+parity ((u+2^b.width*s)/h))%2) := by
  dsimp only [step]
  obtain ⟨hq,hr⟩ := split_step D h (2^b.width) r s b.digit hD hh
  rw [hq,hr]
  have idx : ((2^b.width*r+b.digit)/D+2^b.width*s)%h =
      (s+(2^b.width*r+b.digit)/D)%h := by
    simpa only [Nat.ModEq, one_mul, Nat.add_comm s] using
      (Nat.ModEq.refl ((2^b.width*r+b.digit)/D)).add (hw.mul (Nat.ModEq.refl s))
  rw [idx]

/-- This single summary recovers both the final carry and the accumulated bit parity of every start. -/
theorem all_fibers (D h : ℕ) (hD : 0<D) (hh : 0<h) (bs : List Block)
    (hw : ∀ b ∈ bs, 2^b.width ≡ 1 [MOD h]) (r s p : ℕ) (hs : s<h) (hp : p<2) :
    bs.foldl (step (D*h)) (r+D*s,p) =
      let out := summarize D h r bs
      (out.1+D*((s+out.2.shift)%h),(p+out.2.bits s)%2) := by
  induction bs generalizing r s p with
  | nil =>
    simp only [List.foldl_nil,summarize,Nat.add_zero,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hp]
  | cons b bs ih =>
    let n := 2^b.width*r+b.digit
    let u := n/D
    let t := (s+u)%h
    let q := parity ((u+2^b.width*s)/h)
    have one : step (D*h) (r+D*s,p) b = (n%D+D*t,(p+q)%2) :=
      fiber_step D h r s p b hD hh (hw b (by simp))
    have tail : ∀ t ∈ bs, 2^t.width ≡ 1 [MOD h] := fun t ht => hw t (List.mem_cons_of_mem _ ht)
    rw [List.foldl_cons,one,ih tail (n%D) t ((p+q)%2) (Nat.mod_lt _ hh) (Nat.mod_lt _ (by decide))]
    dsimp only [summarize,Action.follow]
    dsimp only [t,u,n,q]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- A general word need not act by a rotation. The slope records multiplication by its radix modulo h. -/
structure Affine where
  slope : ℕ
  offset : ℕ
  bits : ℕ → ℕ

def Affine.next (A : Affine) (h s : ℕ) := (A.slope*s+A.offset)%h

def Affine.follow (A B : Affine) (h : ℕ) : Affine :=
  ⟨B.slope*A.slope, B.slope*A.offset+B.offset,
    fun s => (A.bits s+B.bits (A.next h s))%2⟩

theorem next_follow (A B : Affine) (h s : ℕ) :
    (A.follow B h).next h s = B.next h (A.next h s) := by
  have hmod : (A.slope*s+A.offset)%h ≡ A.slope*s+A.offset [MOD h] :=
    Nat.mod_modEq _ _
  have congru := ((Nat.ModEq.refl B.slope).mul hmod).add (Nat.ModEq.refl B.offset)
  change (B.slope*A.slope*s+(B.slope*A.offset+B.offset))%h =
    (B.slope*((A.slope*s+A.offset)%h)+B.offset)%h
  calc
    _ = (B.slope*(A.slope*s+A.offset)+B.offset)%h := by congr 1; ring
    _ = _ := congru.symm

def wordAffine (h X u : ℕ) : Affine :=
  ⟨X,u,fun s => parity ((u+X*s)/h)⟩

def summarizeAffine (D h : ℕ) (r : ℕ) : List Block → ℕ × Affine
  | [] => (r,⟨1,0,fun _ => 0⟩)
  | b :: bs =>
    let n := 2^b.width*r+b.digit
    let one := wordAffine h (2^b.width) (n/D)
    let out := summarizeAffine D h (n%D) bs
    (out.1,one.follow out.2 h)

theorem fiber_affine_step (D h r s p : ℕ) (b : Block) (hD : 0<D) (hh : 0<h) :
    let n := 2^b.width*r+b.digit
    let A := wordAffine h (2^b.width) (n/D)
    step (D*h) (r+D*s,p) b = (n%D+D*A.next h s,(p+A.bits s)%2) := by
  dsimp only [step,wordAffine,Affine.next]
  obtain ⟨hq,hr⟩ := split_step D h (2^b.width) r s b.digit hD hh
  rw [hq,hr]
  rw [Nat.add_comm (2^b.width*s) ((2^b.width*r+b.digit)/D)]

/-- Arbitrary block widths compose, including a final short word. A single affine summary
recovers both outputs for every starting fiber. -/
theorem all_affine (D h : ℕ) (hD : 0<D) (hh : 0<h) (bs : List Block)
    (r s p : ℕ) (hs : s<h) (hp : p<2) :
    bs.foldl (step (D*h)) (r+D*s,p) =
      let out := summarizeAffine D h r bs
      (out.1+D*out.2.next h s,(p+out.2.bits s)%2) := by
  induction bs generalizing r s p with
  | nil =>
    simp only [List.foldl_nil,summarizeAffine,Affine.next,one_mul,Nat.add_zero,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hp]
  | cons b bs ih =>
    let n := 2^b.width*r+b.digit
    let A := wordAffine h (2^b.width) (n/D)
    have hfirst : step (D*h) (r+D*s,p) b = (n%D+D*A.next h s,(p+A.bits s)%2) :=
      fiber_affine_step D h r s p b hD hh
    rw [List.foldl_cons,hfirst,ih (n%D) (A.next h s) ((p+A.bits s)%2) (Nat.mod_lt _ hh) (Nat.mod_lt _ (by decide))]
    change (_,_) = ((summarizeAffine D h (n%D) bs).1+D*((A.follow (summarizeAffine D h (n%D) bs).2 h).next h s),
      (p+(A.follow (summarizeAffine D h (n%D) bs).2 h).bits s)%2)
    rw [next_follow]
    simp only [Affine.follow, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/- The padded append identity is shared with the public periodic-column proof. -/
private lemma count_ones_append (x w c : ℕ) (hc : c < 2^w) :
    (Nat.digits 2 (x * 2^w + c)).count 1 =
      (Nat.digits 2 x).count 1 + (Nat.digits 2 c).count 1 := by
  let ones (n : ℕ) := (Nat.digits 2 n).count 1
  change ones (x * 2^w + c) = ones x + ones c
  have hlen : (Nat.digits 2 c).length ≤ w := (Nat.digits_length_le_iff (by decide : 1 < 2) _).mpr hc
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (m := x) (n := c)
    (k := w - (Nat.digits 2 c).length) (by decide)
  by_cases hx : x = 0
  · simp [hx, ones]
  have e := h (Nat.pos_of_ne_zero hx)
  rw [show (Nat.digits 2 c).length + (w - (Nat.digits 2 c).length) = w by omega] at e
  unfold ones
  rw [show x * 2 ^ w + c = c + 2^w*x by ring, ← e]
  simp [List.count_replicate, Nat.add_comm]

def appendValue (x : ℕ) (b : Block) := 2^b.width*x+b.digit

theorem step_eq_quotient (D x : ℕ) (b : Block) (hD : 0<D) (hb : b.digit<2^b.width) :
    step D (x%D,parity (x/D)) b = ((appendValue x b)%D,parity ((appendValue x b)/D)) := by
  let X := 2^b.width
  let u := X*(x%D)+b.digit
  have hu : u < X*D := calc
    X*(x%D)+b.digit < X*(x%D)+X := Nat.add_lt_add_left hb _
    _ = X*(x%D+1) := by ring
    _ ≤ X*D := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.mod_lt _ hD))
  have hsmall : u/D < 2^b.width := (Nat.div_lt_iff_lt_mul hD).2 hu
  have repr : appendValue x b = u+D*((x/D)*X) := calc
    _ = X*(x%D+D*(x/D))+b.digit := by rw [Nat.mod_add_div]; rfl
    _ = _ := by dsimp only [u]; ring
  have rem : (appendValue x b)%D=u%D := by rw [repr,Nat.add_mul_mod_self_left]
  have div : (appendValue x b)/D=(x/D)*X+u/D := by
    rw [repr,Nat.add_mul_div_left _ _ hD,Nat.add_comm]
  change (u%D,(parity (x/D)+parity (u/D))%2)=(_,_)
  rw [rem,div]
  have pc : parity ((x/D)*2^b.width+u/D)=(parity (x/D)+parity (u/D))%2 := by
    unfold parity
    rw [count_ones_append _ _ _ hsmall]
    simp only [Nat.mod_add_mod,Nat.add_mod_mod]
  rw [show X=2^b.width from rfl,pc]

theorem fold_eq_quotient (D : ℕ) (hD : 0<D) (bs : List Block) (x : ℕ)
    (hb : ∀ b ∈ bs, b.digit<2^b.width) :
    bs.foldl (step D) (x%D,parity (x/D)) =
      ((bs.foldl appendValue x)%D,parity ((bs.foldl appendValue x)/D)) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [step_eq_quotient D x b hD (hb _ (by simp))]
    exact ih _ (fun e he => hb e (List.mem_cons_of_mem _ he))

/-- The affine tables calculate the actual binary Hamming parity of the integer quotient,
for every member of the fiber. -/
theorem affine_binary_quotient (D h : ℕ) (hD : 0<D) (hh : 0<h) (bs : List Block)
    (hb : ∀ b ∈ bs, b.digit<2^b.width) (r s : ℕ) (hr : r<D) (hs : s<h) :
    let out := summarizeAffine D h r bs
    let whole := bs.foldl appendValue (r+D*s)
    (whole%(D*h),parity (whole/(D*h))) = (out.1+D*out.2.next h s,out.2.bits s%2) := by
  have hlt : r+D*s < D*h := calc
    _ < D+D*s := Nat.add_lt_add_right hr _
    _ = D*(s+1) := by ring
    _ ≤ D*h := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hs)
  have long := fold_eq_quotient (D*h) (Nat.mul_pos hD hh) bs (r+D*s) hb
  rw [Nat.mod_eq_of_lt hlt,Nat.div_eq_of_lt hlt,show parity 0=0 by decide] at long
  have aff := all_affine D h hD hh bs r s 0 hs (by decide)
  simp only [Nat.zero_add] at aff
  exact long.symm.trans aff

def digitMask (X h u s : ℕ) := parity ((X*s+u)/h)

/-- Incrementing the common quotient changes a fiber bit only at a divisibility boundary. -/
theorem mask_change_divides {X h u s : ℕ}
    (changes : digitMask X h (u+1) s ≠ digitMask X h u s) :
    h ∣ X*s+(u+1) := by
  by_contra hn
  have bad : ¬ h ∣ (X*s+u)+1 := by simpa only [Nat.add_assoc] using hn
  have eq := Nat.succ_div_of_not_dvd bad
  apply changes
  unfold digitMask
  rw [← Nat.add_assoc,eq]

/-- If the radix is invertible modulo h, successive lookup masks differ in at most one position. -/
theorem mask_changes_at_most_one {X h u s t : ℕ} (cop : Nat.gcd h X=1)
    (hs : s<h) (ht : t<h)
    (is_s : digitMask X h (u+1) s ≠ digitMask X h u s)
    (is_t : digitMask X h (u+1) t ≠ digitMask X h u t) : s=t := by
  have zs : X*s+(u+1) ≡ 0 [MOD h] := Nat.modEq_zero_iff_dvd.mpr (mask_change_divides is_s)
  have zt : X*t+(u+1) ≡ 0 [MOD h] := Nat.modEq_zero_iff_dvd.mpr (mask_change_divides is_t)
  have mult := Nat.ModEq.add_right_cancel' (u+1) (zs.trans zt.symm)
  exact (Nat.ModEq.cancel_left_of_coprime cop mult).eq_of_lt_of_lt hs ht

def repeatBlocks (bs : List Block) : ℕ → List Block
  | 0 => []
  | n+1 => bs ++ repeatBlocks bs n

def repeatAction (A : Affine) (h s p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (s,p)
  | n+1 => repeatAction A h (A.next h s) ((p+A.bits s)%2) n

/-- A block returning its common remainder can be scanned once; composing its action
computes the carries and quotient parities of any number of repetitions. -/
theorem cycle_summary (D h : ℕ) (hD : 0<D) (hh : 0<h) (bs : List Block) (r : ℕ)
    (returns : (summarizeAffine D h r bs).1=r) (n s p : ℕ) (hs : s<h) (hp : p<2) :
    (repeatBlocks bs n).foldl (step (D*h)) (r+D*s,p) =
      let st := repeatAction (summarizeAffine D h r bs).2 h s p n
      (r+D*st.1,st.2) := by
  induction n generalizing s p with
  | zero => rfl
  | succ n ih =>
    rw [repeatBlocks,List.foldl_append]
    have one := all_affine D h hD hh bs r s p hs hp
    change bs.foldl (step (D*h)) (r+D*s,p) = ((summarizeAffine D h r bs).1+D*(summarizeAffine D h r bs).2.next h s,(p+(summarizeAffine D h r bs).2.bits s)%2) at one
    rw [returns] at one
    rw [one]
    exact ih _ _ (Nat.mod_lt _ hh) (Nat.mod_lt _ (by decide))

end PascalFiber

#print axioms PascalFiber.split_step
#print axioms PascalFiber.all_fibers

#print axioms PascalFiber.all_affine

#print axioms PascalFiber.affine_binary_quotient

#print axioms PascalFiber.mask_changes_at_most_one

#print axioms PascalFiber.cycle_summary
