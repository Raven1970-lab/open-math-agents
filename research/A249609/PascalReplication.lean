import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Signed replication of rows 2^a−1 over a prime-power residue ring.
Auxiliary research on the A249609 variable-column branch. -/
namespace PascalReplication
open Polynomial Finset
open scoped Polynomial

/-- Congruence modulo two gains one power of two at each squaring. -/
theorem two_power_lift {R : Type*} [CommRing R] {x y : R}
    (h : (2:R) ∣ x-y) (a : ℕ) :
    (2:R)^(a+1) ∣ x^(2^a)-y^(2^a) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    obtain ⟨v,hv⟩ := ih
    have hx : x^(2^a) = y^(2^a)+(2:R)^(a+1)*v := by
      linear_combination hv
    refine ⟨v*(y^(2^a)+(2:R)^a*v), ?_⟩
    rw [show (2:ℕ)^(a+1)=(2:ℕ)^a*2 by rw [pow_succ], pow_mul, pow_mul, hx]
    simp only [pow_succ]
    ring

private theorem sub_frobenius {R : Type*} [CommRing R] (x:R) (b:ℕ) :
    (2:R) ∣ (1-x)^(2^b)-(1-x^(2^b)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨v,hv⟩ := ih
    have hx : (1-x)^(2^b)=1-x^(2^b)+2*v := by linear_combination hv
    refine ⟨(x^(2^b))^2-x^(2^b)+2*v*(1-x^(2^b))+2*v^2, ?_⟩
    rw [show (2:ℕ)^(b+1)=(2:ℕ)^b*2 by rw [pow_succ], pow_mul, pow_mul, hx]
    ring

/-- A whole signed Pascal row is block-replicated modulo 2^(a+1). -/
theorem block_identity (a b:ℕ) :
    (1-(X : (ZMod (2^(a+1)))[X]))^((2^b)*(2^a)-1)
      = (∑ t ∈ range (2^b), (X : (ZMod (2^(a+1)))[X])^t) *
        (1-X^(2^b))^(2^a-1) := by
  let R := ZMod (2^(a+1))
  let x : R[X] := X
  let N : ℕ := 2^a
  let K : ℕ := 2^b
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hK : 1 ≤ K := Nat.one_le_two_pow
  have hNK : 1 ≤ K*N := Nat.mul_pos hK hN
  have hz : (2:R)^(a+1)=0 := by
    change (2:ZMod (2^(a+1)))^(a+1)=0
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(a+1))
  have hzP : (2:R[X])^(a+1)=0 := by
    simpa only [map_pow,map_ofNat,map_zero] using congrArg (Polynomial.C : R →+* R[X]) hz
  have hd := two_power_lift (sub_frobenius x b) a
  rw [hzP, zero_dvd_iff] at hd
  have hb : (1-x)^(K*N) = (1-x^K)^N := by
    simpa only [K,N,pow_mul] using sub_eq_zero.mp hd
  have hc : (1-x)*(1-x)^(K*N-1) =
      (1-x)*((∑ t ∈ range K,x^t)*(1-x^K)^(N-1)) := by
    calc
      _=(1-x)^(K*N) := by rw [←pow_succ',Nat.sub_add_cancel hNK]
      _=(1-x^K)^N := hb
      _=(1-x^K)*(1-x^K)^(N-1) := by rw [←pow_succ',Nat.sub_add_cancel hN]
      _=_ := by rw [←mul_assoc,mul_comm (1-x) _,geom_sum_mul_neg]
  change (1-x)^(K*N-1) = (∑ t ∈ range K,x^t)*(1-x^K)^(N-1)
  apply (monic_X_sub_C (1:R)).isRegular.1
  change (x-C (1:R))*(1-x)^(K*N-1) = (x-C (1:R))*_
  rw [C_1]
  linear_combination -hc

/-- On a single residue block, the unique contributing monomial is X^r. -/
private theorem geom_expand_coeff {R:Type*} [CommRing R] (K s r:ℕ) (hK:0<K)
    (hr:r<K) (f:R[X]) :
    ((∑ j ∈ range K,(X:R[X])^j) * expand R K f).coeff (s*K+r) = f.coeff s := by
  classical
  rw [sum_mul]
  change (lcoeff R (s*K+r)) (∑ j ∈ range K, X^j * expand R K f) = _
  rw [map_sum, sum_eq_single r]
  · change (X^r * expand R K f).coeff (s*K+r) = f.coeff s
    rw [coeff_X_pow_mul,coeff_expand_mul hK]
  · intro j hj hjr
    change (X^j * expand R K f).coeff (s*K+r) = 0
    rw [coeff_X_pow_mul']
    split_ifs with le
    · rw [coeff_expand hK,if_neg]
      intro h
      have hmod := Nat.mod_eq_zero_of_dvd h
      have hjlt := mem_range.mp hj
      have eq : (s*K+r-j)+j=s*K+r := Nat.sub_add_cancel le
      have hm : ((s*K+r-j)+j)%K = (s*K+r)%K := congrArg (fun v => v%K) eq
      rw [Nat.add_mod, hmod, Nat.zero_add, Nat.mod_eq_of_lt hjlt,
        Nat.mod_eq_of_lt hjlt, Nat.mul_add_mod_of_lt hr] at hm
      exact hjr hm
    · rfl
  · intro h; exact (h (mem_range.mpr hr)).elim

/-- Coefficientwise form, at arbitrary index s*K+r. -/
theorem signed_block_coeff (a b s r:ℕ) (hr:r<2^b) :
   ((1-(X : (ZMod (2^(a+1)))[X]))^((2^b)*(2^a)-1)).coeff (s*2^b+r)
      = ((1-(X : (ZMod (2^(a+1)))[X]))^(2^a-1)).coeff s := by
  rw [block_identity]
  let R:=ZMod (2^(a+1))
  have he : (1-(X:R[X])^(2^b))^(2^a-1) =
      expand R (2^b) ((1-X)^(2^a-1)) := by simp [map_sub,map_pow]
  rw [he,geom_expand_coeff (2^b) s r (by positivity) hr]


/-- The unsigned binomial with the sign of its index. -/
theorem coeff_one_sub_X_pow (R:Type*) [CommRing R] (n k:ℕ) :
    ((1-(X:R[X]))^n).coeff k = (-1:R)^k * (n.choose k:R) := by
  have h : (1-(X:R[X])) = C (-1:R) * (X+C (-1:R)) := by
    simp only [map_neg,map_one]
    ring
  rw [h,mul_pow,←map_pow,coeff_C_mul,coeff_X_add_C_pow]
  by_cases hk : k≤n
  · rw [←mul_assoc,←pow_add,show n+(n-k)=2*(n-k)+k by omega,pow_add,pow_mul]
    norm_num
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- Explicit signed binomial congruence for every index of the fine row. -/
theorem signed_binomial_replication (a b t:ℕ) :
    (-1:ZMod (2^(a+1)))^t * (((2^b*2^a-1).choose t:ℕ):ZMod (2^(a+1))) =
    (-1:ZMod (2^(a+1)))^(t/2^b) *
      (((2^a-1).choose (t/2^b):ℕ):ZMod (2^(a+1))) := by
  have hp : 0 < 2^b := by positivity
  have h := signed_block_coeff a b (t/2^b) (t%2^b) (Nat.mod_lt t hp)
  have ht : t/2^b*2^b+t%2^b = t := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  simpa only [ht,coeff_one_sub_X_pow] using h

/-- If d*(s+1)=N+1 and d*(t+1)=K*N+1, the fine index t is in block s. -/
theorem divisor_index_block {d N K s t:ℕ} (hd:0<d) (hK:0<K)
    (hs:d*(s+1)=N+1) (ht:d*(t+1)=K*N+1) : t/K=s := by
  cases d with
  | zero => omega
  | succ d =>
    cases K with
    | zero => omega
    | succ k =>
      have hx := congrArg (fun v:ℕ => v*(k+1)) hs
      change (d+1)*(s+1)*(k+1) = (N+1)*(k+1) at hx
      apply Nat.div_eq_of_lt_le
      · apply Nat.le_of_mul_le_mul_left (c:=d+1) _ (by omega)
        nlinarith only [hx,ht,Nat.zero_le (d*k)]
      · by_contra! hn
        have hev := Nat.mul_le_mul_left (d+1) hn
        nlinarith only [hx,ht,hev,Nat.zero_le d,Nat.zero_le k]

/-- The normalized coefficient is integral, with its denominator cleared
against the preceding Pascal row. -/
theorem normalized_choose {N j:ℕ} (hN:0<N) (hj:0<j) (hc:N.Coprime j) :
    N ∣ N.choose j ∧ j*(N.choose j/N)=(N-1).choose (j-1) := by
  have he := Nat.add_one_mul_choose_eq (N-1) (j-1)
  rw [Nat.sub_add_cancel hN,Nat.sub_add_cancel hj] at he
  have hd : N ∣ N.choose j * j := he ▸ dvd_mul_right _ _
  have hd' : N ∣ N.choose j := hc.dvd_of_dvd_mul_right hd
  refine ⟨hd',Nat.mul_left_cancel hN ?_⟩
  calc
    N*(j*(N.choose j/N)) = ((N.choose j/N)*N)*j := by ring
    _=N.choose j*j := by rw [Nat.div_mul_cancel hd']
    _=_ := he.symm


/-- Every in-range entry of row 2^a−1 is odd. -/
theorem row_predecessor_odd (a t:ℕ) (ht:t<2^a) :
    Odd ((2^a-1).choose t) := by
  have hh := signed_binomial_replication 0 a t
  have hneg : (-1:ZMod 2)=1 := by decide
  apply ZMod.natCast_eq_one_iff_odd.mp
  simpa [Nat.div_eq_of_lt ht,hneg] using hh

/-- The normalization remains odd at each odd column of a dyadic row. -/
theorem normalized_dyadic_odd (a s:ℕ) (hs:s<2^a) (he:Even s) :
    Odd ((2^a).choose (s+1)/2^a) := by
  have hj : Odd (s+1) := by obtain ⟨v,hv⟩:=he; exact ⟨v,by omega⟩
  have cop : (2^a).Coprime (s+1) := hj.coprime_two_left.pow_left a
  have hr := (normalized_choose (N:=2^a) (j:=s+1) (by positivity) (by omega) cop).2
  simp only [Nat.add_sub_cancel] at hr
  have hz := (row_predecessor_odd a s hs).natCast_zmod_two
  rw [←hr,Nat.cast_mul,hj.natCast_zmod_two,one_mul] at hz
  exact ZMod.natCast_eq_one_iff_odd.mp hz

/-- Exact changed bit. The two even indices are the predecessors of the odd
columns (2^a+1)/d and (2^(a+b+1)+1)/d. -/
theorem normalized_dyadic_flip (a b d s t:ℕ) (hd:0<d) (hs:s<2^a)
    (hsEven:Even s) (htEven:Even t)
    (hds:d*(s+1)=2^a+1) (hdt:d*(t+1)=2^(b+1)*2^a+1) :
    let N:=2^a
    let NN:ℕ:=2^(b+1)*N
    NN.choose (t+1)/NN ≡ N.choose (s+1)/N+N [MOD 2^(a+1)] := by
  let R:=ZMod (2^(a+1))
  let N:ℕ:=2^a
  let K:ℕ:=2^(b+1)
  let B:ℕ:=N.choose (s+1)/N
  let B':=(K*N).choose (t+1)/(K*N)
  change B' ≡ B+N [MOD 2^(a+1)]
  have hN : 0<N := Nat.two_pow_pos _
  have hK : 0<K := Nat.two_pow_pos _
  have hjs : Odd (s+1) := by obtain ⟨v,hv⟩:=hsEven; exact ⟨v,by omega⟩
  have hjt : Odd (t+1) := by obtain ⟨v,hv⟩:=htEven; exact ⟨v,by omega⟩
  have cs : N.Coprime (s+1) := hjs.coprime_two_left.pow_left a
  have ct : (K*N).Coprime (t+1) := by
    change (2^(b+1)*2^a).Coprime (t+1)
    rw [←pow_add]
    exact hjt.coprime_two_left.pow_left _
  have ns : (s+1)*B=(N-1).choose s := by
    simpa [B] using (normalized_choose hN (Nat.succ_pos s) cs).2
  have nt : (t+1)*B'=(K*N-1).choose t := by
    simpa [B'] using (normalized_choose (Nat.mul_pos hK hN) (Nat.succ_pos t) ct).2
  have sp := signed_binomial_replication a (b+1) t
  have hf : t/K=s := divisor_index_block hd hK hds hdt
  change (-1:R)^t * (((K*N-1).choose t):R) =
       (-1:R)^(t/K) * (((N-1).choose (t/K)):R) at sp
  rw [hf,htEven.neg_one_pow,hsEven.neg_one_pow,one_mul,one_mul,←nt,←ns] at sp
  have sc : (d:R)*((s+1:ℕ):R) = (N:R)+1 := by
    rw [←Nat.cast_mul,hds,Nat.cast_add,Nat.cast_one]
  have hdvd : 2^(a+1) ∣ K*N := by
    refine ⟨2^b,?_⟩
    change 2^(b+1)*2^a = 2^(a+1)*2^b
    rw [pow_succ,pow_succ]
    ring
  have hz : ((K*N:ℕ):R)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have tc : (d:R)*((t+1:ℕ):R) = 1 := by
    rw [←Nat.cast_mul,hdt,Nat.cast_add,Nat.cast_one]
    change ((K*N:ℕ):R)+1=1
    rw [hz,zero_add]
  rw [Nat.cast_mul,Nat.cast_mul] at sp
  have hB : (B':R)=((N:R)+1)*(B:R) := by
    calc
      _= ((d:R)*((t+1:ℕ):R))*(B':R) := by rw [tc,one_mul]
      _= ((d:R)*((s+1:ℕ):R))*(B:R) := by
        rw [mul_assoc,mul_assoc,sp]
      _= _ := by rw [sc]
  have hbOdd : Odd B := normalized_dyadic_odd a s hs hsEven
  obtain ⟨u,hu⟩:=hbOdd
  have htwoN : (2:R)*(N:R)=0 := by
    have hh : 2*N=2^(a+1) := by rw [pow_succ]; exact Nat.mul_comm _ _
    calc
      (2:R)*(N:R) = ((2*N:ℕ):R) := by rw [Nat.cast_mul,Nat.cast_ofNat]
      _=0 := by rw [hh]; exact ZMod.natCast_self _
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_add,hB]
  have huc : (B:R)=2*(u:R)+1 := by
    rw [hu,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [huc]
  linear_combination (u:R)*htwoN


/-- A natural-number half-period congruence written as an exact odd multiple
in the integers, without assuming which of the two numbers is larger. -/
theorem exact_odd_factor {x y a:ℕ}
    (h:y ≡ x+2^a [MOD 2^(a+1)]) :
    ∃ u:ℤ, (y:ℤ)-x=(2:ℤ)^a*(2*u+1) := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp (Int.natCast_modEq_iff.mpr h.symm)
  have hu' : (y:ℤ)=(x:ℤ)+(2:ℤ)^a+(2:ℤ)^(a+1)*u := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using hu
  rw [pow_succ] at hu'
  exact ⟨u,by linear_combination hu'⟩

/-- The two divisor identities alone force integral odd normalizations whose
difference is an odd multiple of exactly the smaller row length. -/
theorem divisor_normalized_exact (a b d s t:ℕ) (hd:1<d)
    (hds:d*(s+1)=2^(a+1)+1)
    (hdt:d*(t+1)=2^(b+1)*2^(a+1)+1) :
    let N:ℕ:=2^(a+1)
    let NN:ℕ:=2^(b+1)*N
    let B:ℕ:=N.choose (s+1)/N
    let B':ℕ:=NN.choose (t+1)/NN
    N∣N.choose (s+1) ∧ NN∣NN.choose (t+1) ∧ Odd B ∧ Odd B' ∧
       ∃ u:ℤ, (B':ℤ)-B=(N:ℤ)*(2*u+1) := by
  let N:ℕ:=2^(a+1)
  let K:ℕ:=2^(b+1)
  have hnn : K*N=2^((b+1)+(a+1)) := (pow_add _ _ _).symm
  have hs : s<N := by
    have hh := Nat.mul_le_mul_right (s+1) hd
    change s<2^(a+1)
    omega
  have ht : t<K*N := by
    have hh := Nat.mul_le_mul_right (t+1) hd
    change t<2^(b+1)*2^(a+1)
    omega
  have eo : Odd (d*(s+1)) := by
    rw [hds]; exact ⟨2^a,by rw [pow_succ]; omega⟩
  have eo' : Odd (d*(t+1)) := by
    rw [hdt]; refine ⟨2^(b+1)*2^a,?_⟩
    rw [pow_succ 2 a]; ring
  have hjs := (Nat.odd_mul.mp eo).2
  have hjt := (Nat.odd_mul.mp eo').2
  have es : Even s := by obtain ⟨v,hv⟩:=hjs; exact ⟨v,by omega⟩
  have et : Even t := by obtain ⟨v,hv⟩:=hjt; exact ⟨v,by omega⟩
  have ds := (normalized_choose (Nat.two_pow_pos (a+1)) (Nat.succ_pos s)
    (hjs.coprime_two_left.pow_left (a+1))).1
  have dt : K*N ∣ (K*N).choose (t+1) := by
    rw [hnn]
    exact (normalized_choose (Nat.two_pow_pos _) (Nat.succ_pos t)
      (hjt.coprime_two_left.pow_left _)).1
  have os := normalized_dyadic_odd (a+1) s hs es
  have ot : Odd ((K*N).choose (t+1)/(K*N)) := by
    rw [hnn] at ht ⊢
    exact normalized_dyadic_odd _ t ht et
  exact ⟨ds,dt,os,ot,by
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using
      exact_odd_factor (normalized_dyadic_flip (a+1) b d s t (by omega) hs es et hds hdt)⟩

#print axioms exact_odd_factor
#print axioms divisor_normalized_exact

#print axioms row_predecessor_odd
#print axioms normalized_dyadic_odd
#print axioms normalized_dyadic_flip

#print axioms signed_binomial_replication
#print axioms divisor_index_block
#print axioms normalized_choose

#print axioms two_power_lift
#print axioms block_identity
#print axioms signed_block_coeff
end PascalReplication
