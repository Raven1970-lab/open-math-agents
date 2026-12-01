import PascalCertCommon

/- High-to-low division certificates for column 21. The falling-factorial word follows the merged column-20 reduction by volskew90. -/
namespace PascalColumn21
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


private def word21 : List (Bool × ℕ) :=
  [(false, 0), (false, 2432902008176640000), (true, 28140540110657503232), (false, 13803759753640703999), (true, 24022556902268114432), (false, 8037811822645051775), (true, 33293508629471496032), (false, 1206647803780373359), (true, 36582154504257712592), (false, 63030812099294895), (true, 36883345847553591782), (false, 1307535010540394), (true, 36893352562236203702), (false, 11310276995380), (true, 36893487391307918732), (false, 40171771629), (true, 36893488145746822412), (false, 53327945), (true, 36893488147417846382), (false, 20614), (true, 36893488147419103022), (false, 0)]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem falling21 (x B : ℕ) (hx : 0 < x) (hB : B = 36893488147419103232) :
    word21.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 21 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 36893488147419103022) 20614) 36893488147417846382) 53327945) 36893488145746822412) 40171771629) 36893487391307918732) 11310276995380) 36893352562236203702) 1307535010540394) 36883345847553591782) 63030812099294895) 36582154504257712592) 1206647803780373359) 33293508629471496032) 8037811822645051775) 24022556902268114432) 13803759753640703999) 28140540110657503232) 2432902008176640000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 36893488147419103232) :
            y.succ * 36893488147419103232 - j = y * 36893488147419103232 + (36893488147419103232 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 36893488147419103232).descFactorial j = r)
            (hj : j ≤ 36893488147419103232) :
            (y.succ * 36893488147419103232).descFactorial (j+1) = (y * 36893488147419103232 + (36893488147419103232 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 36893488147419103232).descFactorial 0 = 1 := rfl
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
        rw [f21]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring


private def bitsParity : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | h + 1, n =>
    let w := 8 * 2^h
    bitsParity h ((n >>> w) ^^^ (n &&& ((1 <<< w) - 1)))

private theorem bitsParity_spec (h n : ℕ) : bitsParity h n = wt n % 2 := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [bitsParity, ih, xorParity, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    have hjoin := count_ones_append (n / 2^(8 * 2^h)) (8 * 2^h) (n % 2^(8 * 2^h))
      (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at hjoin
    exact congrArg (· % 2) hjoin.symm

private def directStep (e level : ℕ) (st : ℕ × ℕ) (s : Bool × ℕ) : ℕ × ℕ :=
  let fill := if s.1 then (1 <<< e) - 1 else 0
  let v := (((st.1 <<< e) + fill) <<< 65) + s.2
  (v % 194896477400625, (st.2 + bitsParity level (v / 194896477400625)) % 2)

private theorem directStep_spec (e level n : ℕ) (s : Bool × ℕ)
    (hs : s.2 < 2^65) :
    directStep e level (n % 194896477400625, wt (n / 194896477400625) % 2) s =
      let v := (n * 2^e + (if s.1 then 2^e - 1 else 0)) * 2^65 + s.2
      (v % 194896477400625, wt (v / 194896477400625) % 2) := by
  let fill : ℕ := if s.1 then 2^e - 1 else 0
  let c := fill * 2^65 + s.2
  have hfill : fill < 2^e := by
    dsimp [fill]
    cases s.1 <;> simp
  have hc : c < 2^(e+65) := by
    dsimp [c]
    rw [pow_add]
    nlinarith only [Nat.mul_le_mul_right (2^65) (Nat.succ_le_of_lt hfill), hs]
  have hj (x : ℕ) : x * 2^(e+65) + c =
      (x * 2^e + fill) * 2^65 + s.2 := by
    dsimp [c]
    rw [pow_add]
    ring
  have hx := stepPlain_spec 194896477400625 (e+65) c n (by decide) hc
  simp only [stepPlain, hj] at hx
  simpa only [directStep, Nat.shiftLeft_eq, one_mul, bitsParity_spec, fill] using hx

private theorem directFold_spec (e level : ℕ) :
    ∀ (ls : List (Bool × ℕ)) (n : ℕ), (∀ s ∈ ls, s.2 < 2^65) →
    ls.foldl (directStep e level) (n % 194896477400625, wt (n / 194896477400625) % 2) =
      let m := ls.foldl (fun acc s =>
        (acc * 2^e + (if s.1 then 2^e - 1 else 0)) * 2^65 + s.2) n
      (m % 194896477400625, wt (m / 194896477400625) % 2)
  | [], _, _ => rfl
  | s :: ls, n, hlt => by
    simp only [List.foldl_cons]
    rw [directStep_spec e level n s (hlt s (by simp))]
    exact directFold_spec e level ls _ (fun x hx => hlt x (by simp [hx]))

private theorem directEval_eq (r level : ℕ) (hr : 65 ≤ r) :
    (word21.reverse.foldl (directStep (r - 65) level) (0,0)).2 =
    wt ((2 ^ r).descFactorial 21 / 194896477400625) % 2 := by
  have hf := directFold_spec (r - 65) level word21.reverse 0
    (by intro s hs; rw [List.mem_reverse] at hs; revert s hs; decide)
  have hh : (0 % 194896477400625, wt (0 / 194896477400625) % 2) = (0, 0) := by rfl
  simp only [hh, List.foldl_reverse] at hf
  have hfall := falling21 (2^(r-65)) (2^65) (by positivity) (by decide)
  rw [← pow_add, Nat.sub_add_cancel hr] at hfall
  have he := congrArg Prod.snd hf
  rw [List.foldl_reverse]
  simpa only [hfall] using he

private theorem tr0_0 : directStep 1496280 18 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr0_1 : directStep 1496280 18 (0, 0) (true, 36893488147419103022) = (62500745607122, 0) := by decide +kernel

private theorem tr0_2 : directStep 1496280 18 (62500745607122, 0) (false, 20614) = (162226921571618, 0) := by decide +kernel

private theorem tr0_3 : directStep 1496280 18 (162226921571618, 0) (true, 36893488147417846382) = (74275777647408, 0) := by decide +kernel

private theorem tr0_4 : directStep 1496280 18 (74275777647408, 0) (false, 53327945) = (104012831129651, 1) := by decide +kernel

private theorem tr0_5 : directStep 1496280 18 (104012831129651, 1) (true, 36893488145746822412) = (60406004036394, 0) := by decide +kernel

private theorem tr0_6 : directStep 1496280 18 (60406004036394, 0) (false, 40171771629) = (25722045410562, 1) := by decide +kernel

private theorem tr0_7 : directStep 1496280 18 (25722045410562, 1) (true, 36893487391307918732) = (27388429482791, 1) := by decide +kernel

private theorem tr0_8 : directStep 1496280 18 (27388429482791, 1) (false, 11310276995380) = (99442285770242, 1) := by decide +kernel

private theorem tr0_9 : directStep 1496280 18 (99442285770242, 1) (true, 36893352562236203702) = (125043740032146, 1) := by decide +kernel

private theorem tr0_10 : directStep 1496280 18 (125043740032146, 1) (false, 1307535010540394) = (149924270179241, 1) := by decide +kernel

private theorem tr0_11 : directStep 1496280 18 (149924270179241, 1) (true, 36883345847553591782) = (180832036420269, 0) := by decide +kernel

private theorem tr0_12 : directStep 1496280 18 (180832036420269, 0) (false, 63030812099294895) = (182169345350328, 1) := by decide +kernel

private theorem tr0_13 : directStep 1496280 18 (182169345350328, 1) (true, 36582154504257712592) = (121138327665338, 1) := by decide +kernel

private theorem tr0_14 : directStep 1496280 18 (121138327665338, 1) (false, 1206647803780373359) = (79967365191575, 1) := by decide +kernel

private theorem tr0_15 : directStep 1496280 18 (79967365191575, 1) (true, 33293508629471496032) = (79091668379907, 1) := by decide +kernel

private theorem tr0_16 : directStep 1496280 18 (79091668379907, 1) (false, 8037811822645051775) = (156586360526774, 1) := by decide +kernel

private theorem tr0_17 : directStep 1496280 18 (156586360526774, 1) (true, 24022556902268114432) = (73376703468000, 0) := by decide +kernel

private theorem tr0_18 : directStep 1496280 18 (73376703468000, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr0_19 : directStep 1496280 18 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr0_20 : directStep 1496280 18 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr0_21 : directStep 1496280 18 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer0 : wt ((2 ^ 1496345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 1496345 18 (by decide)]
  rw [show 1496345 - 65 = 1496280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr0_0, tr0_1, tr0_2, tr0_3, tr0_4, tr0_5, tr0_6, tr0_7, tr0_8, tr0_9, tr0_10, tr0_11, tr0_12, tr0_13, tr0_14, tr0_15, tr0_16, tr0_17, tr0_18, tr0_19, tr0_20, tr0_21]

private theorem tr1_0 : directStep 32114280 22 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr1_1 : directStep 32114280 22 (0, 0) (true, 36893488147419103022) = (164589376626497, 1) := by decide +kernel

private theorem tr1_2 : directStep 32114280 22 (164589376626497, 1) (false, 20614) = (69419075190368, 1) := by decide +kernel

private theorem tr1_3 : directStep 32114280 22 (69419075190368, 1) (true, 36893488147417846382) = (167083624028658, 0) := by decide +kernel

private theorem tr1_4 : directStep 32114280 22 (167083624028658, 0) (false, 53327945) = (122574400405901, 1) := by decide +kernel

private theorem tr1_5 : directStep 32114280 22 (122574400405901, 1) (true, 36893488145746822412) = (153213850417644, 1) := by decide +kernel

private theorem tr1_6 : directStep 32114280 22 (153213850417644, 1) (false, 40171771629) = (16441260772437, 0) := by decide +kernel

private theorem tr1_7 : directStep 32114280 22 (16441260772437, 0) (true, 36893487391307918732) = (110915491225916, 0) := by decide +kernel

private theorem tr1_8 : directStep 32114280 22 (110915491225916, 0) (false, 11310276995380) = (136565424322742, 1) := by decide +kernel

private theorem tr1_9 : directStep 32114280 22 (136565424322742, 1) (true, 36893352562236203702) = (60078247565271, 0) := by decide +kernel

private theorem tr1_10 : directStep 32114280 22 (60078247565271, 0) (false, 1307535010540394) = (75677993074241, 1) := by decide +kernel

private theorem tr1_11 : directStep 32114280 22 (75677993074241, 1) (true, 36883345847553591782) = (171551251782144, 1) := by decide +kernel

private theorem tr1_12 : directStep 32114280 22 (171551251782144, 1) (false, 63030812099294895) = (191450129988453, 1) := by decide +kernel

private theorem tr1_13 : directStep 32114280 22 (191450129988453, 1) (true, 36582154504257712592) = (130419112303463, 1) := by decide +kernel

private theorem tr1_14 : directStep 32114280 22 (130419112303463, 1) (false, 1206647803780373359) = (135652073020325, 0) := by decide +kernel

private theorem tr1_15 : directStep 32114280 22 (135652073020325, 0) (true, 33293508629471496032) = (51249314465532, 0) := by decide +kernel

private theorem tr1_16 : directStep 32114280 22 (51249314465532, 0) (false, 8037811822645051775) = (17374590954899, 1) := by decide +kernel

private theorem tr1_17 : directStep 32114280 22 (17374590954899, 1) (true, 24022556902268114432) = (184746119125500, 0) := by decide +kernel

private theorem tr1_18 : directStep 32114280 22 (184746119125500, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr1_19 : directStep 32114280 22 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr1_20 : directStep 32114280 22 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr1_21 : directStep 32114280 22 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer1 : wt ((2 ^ 32114345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 32114345 22 (by decide)]
  rw [show 32114345 - 65 = 32114280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr1_0, tr1_1, tr1_2, tr1_3, tr1_4, tr1_5, tr1_6, tr1_7, tr1_8, tr1_9, tr1_10, tr1_11, tr1_12, tr1_13, tr1_14, tr1_15, tr1_16, tr1_17, tr1_18, tr1_19, tr1_20, tr1_21]

private theorem tr2_0 : directStep 62732280 23 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr2_1 : directStep 62732280 23 (0, 0) (true, 36893488147419103022) = (71781530245247, 1) := by decide +kernel

private theorem tr2_2 : directStep 62732280 23 (71781530245247, 1) (false, 20614) = (171507706209743, 0) := by decide +kernel

private theorem tr2_3 : directStep 62732280 23 (171507706209743, 0) (true, 36893488147417846382) = (64994993009283, 0) := by decide +kernel

private theorem tr2_4 : directStep 62732280 23 (64994993009283, 0) (false, 53327945) = (141135969682151, 1) := by decide +kernel

private theorem tr2_5 : directStep 62732280 23 (141135969682151, 1) (true, 36893488145746822412) = (51125219398269, 1) := by decide +kernel

private theorem tr2_6 : directStep 62732280 23 (51125219398269, 1) (false, 40171771629) = (7160476134312, 0) := by decide +kernel

private theorem tr2_7 : directStep 62732280 23 (7160476134312, 0) (true, 36893487391307918732) = (194442552969041, 1) := by decide +kernel

private theorem tr2_8 : directStep 62732280 23 (194442552969041, 1) (false, 11310276995380) = (173688562875242, 1) := by decide +kernel

private theorem tr2_9 : directStep 62732280 23 (173688562875242, 1) (true, 36893352562236203702) = (190009232499021, 1) := by decide +kernel

private theorem tr2_10 : directStep 62732280 23 (190009232499021, 1) (false, 1307535010540394) = (1431715969241, 0) := by decide +kernel

private theorem tr2_11 : directStep 62732280 23 (1431715969241, 0) (true, 36883345847553591782) = (162270467144019, 0) := by decide +kernel

private theorem tr2_12 : directStep 62732280 23 (162270467144019, 0) (false, 63030812099294895) = (5834437225953, 0) := by decide +kernel

private theorem tr2_13 : directStep 62732280 23 (5834437225953, 0) (true, 36582154504257712592) = (139699896941588, 1) := by decide +kernel

private theorem tr2_14 : directStep 62732280 23 (139699896941588, 1) (false, 1206647803780373359) = (191336780849075, 1) := by decide +kernel

private theorem tr2_15 : directStep 62732280 23 (191336780849075, 1) (true, 33293508629471496032) = (23406960551157, 0) := by decide +kernel

private theorem tr2_16 : directStep 62732280 23 (23406960551157, 0) (false, 8037811822645051775) = (73059298783649, 1) := by decide +kernel

private theorem tr2_17 : directStep 62732280 23 (73059298783649, 1) (true, 24022556902268114432) = (101219057382375, 1) := by decide +kernel

private theorem tr2_18 : directStep 62732280 23 (101219057382375, 1) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr2_19 : directStep 62732280 23 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr2_20 : directStep 62732280 23 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr2_21 : directStep 62732280 23 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer2 : wt ((2 ^ 62732345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 62732345 23 (by decide)]
  rw [show 62732345 - 65 = 62732280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr2_0, tr2_1, tr2_2, tr2_3, tr2_4, tr2_5, tr2_6, tr2_7, tr2_8, tr2_9, tr2_10, tr2_11, tr2_12, tr2_13, tr2_14, tr2_15, tr2_16, tr2_17, tr2_18, tr2_19, tr2_20, tr2_21]

private theorem tr5_0 : directStep 154586280 25 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr5_1 : directStep 154586280 25 (0, 0) (true, 36893488147419103022) = (183150945902747, 0) := by decide +kernel

private theorem tr5_2 : directStep 154586280 25 (183150945902747, 0) (false, 20614) = (87980644466618, 1) := by decide +kernel

private theorem tr5_3 : directStep 154586280 25 (87980644466618, 1) (true, 36893488147417846382) = (148522054752408, 0) := by decide +kernel

private theorem tr5_4 : directStep 154586280 25 (148522054752408, 0) (false, 53327945) = (1924200110276, 1) := by decide +kernel

private theorem tr5_5 : directStep 154586280 25 (1924200110276, 1) (true, 36893488145746822412) = (134652281141394, 0) := by decide +kernel

private theorem tr5_6 : directStep 154586280 25 (134652281141394, 0) (false, 40171771629) = (174214599620562, 0) := by decide +kernel

private theorem tr5_7 : directStep 154586280 25 (174214599620562, 0) (true, 36893487391307918732) = (55230783397166, 1) := by decide +kernel

private theorem tr5_8 : directStep 154586280 25 (55230783397166, 1) (false, 11310276995380) = (90161501132117, 0) := by decide +kernel

private theorem tr5_9 : directStep 154586280 25 (90161501132117, 0) (true, 36893352562236203702) = (190009232499021, 0) := by decide +kernel

private theorem tr5_10 : directStep 154586280 25 (190009232499021, 0) (false, 1307535010540394) = (168485839455491, 0) := by decide +kernel

private theorem tr5_11 : directStep 154586280 25 (168485839455491, 0) (true, 36883345847553591782) = (134428113229644, 1) := by decide +kernel

private theorem tr5_12 : directStep 154586280 25 (134428113229644, 1) (false, 63030812099294895) = (33676791140328, 0) := by decide +kernel

private theorem tr5_13 : directStep 154586280 25 (33676791140328, 0) (true, 36582154504257712592) = (167542250855963, 0) := by decide +kernel

private theorem tr5_14 : directStep 154586280 25 (167542250855963, 0) (false, 1206647803780373359) = (163494426934700, 0) := by decide +kernel

private theorem tr5_15 : directStep 154586280 25 (163494426934700, 0) (true, 33293508629471496032) = (134776376208657, 1) := by decide +kernel

private theorem tr5_16 : directStep 154586280 25 (134776376208657, 1) (false, 8037811822645051775) = (45216944869274, 1) := by decide +kernel

private theorem tr5_17 : directStep 154586280 25 (45216944869274, 1) (true, 24022556902268114432) = (45534349553625, 0) := by decide +kernel

private theorem tr5_18 : directStep 154586280 25 (45534349553625, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr5_19 : directStep 154586280 25 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr5_20 : directStep 154586280 25 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr5_21 : directStep 154586280 25 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer5 : wt ((2 ^ 154586345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 154586345 25 (by decide)]
  rw [show 154586345 - 65 = 154586280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr5_0, tr5_1, tr5_2, tr5_3, tr5_4, tr5_5, tr5_6, tr5_7, tr5_8, tr5_9, tr5_10, tr5_11, tr5_12, tr5_13, tr5_14, tr5_15, tr5_16, tr5_17, tr5_18, tr5_19, tr5_20, tr5_21]

private theorem tr9_0 : directStep 277058280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr9_1 : directStep 277058280 26 (0, 0) (true, 36893488147419103022) = (6816037778372, 1) := by decide +kernel

private theorem tr9_2 : directStep 277058280 26 (6816037778372, 1) (false, 20614) = (106542213742868, 1) := by decide +kernel

private theorem tr9_3 : directStep 277058280 26 (106542213742868, 1) (true, 36893488147417846382) = (129960485476158, 1) := by decide +kernel

private theorem tr9_4 : directStep 277058280 26 (129960485476158, 1) (false, 53327945) = (76170477215276, 0) := by decide +kernel

private theorem tr9_5 : directStep 277058280 26 (76170477215276, 0) (true, 36893488145746822412) = (116090711865144, 1) := by decide +kernel

private theorem tr9_6 : directStep 277058280 26 (116090711865144, 1) (false, 40171771629) = (137091461068062, 0) := by decide +kernel

private theorem tr9_7 : directStep 277058280 26 (137091461068062, 0) (true, 36893487391307918732) = (194442552969041, 0) := by decide +kernel

private theorem tr9_8 : directStep 277058280 26 (194442552969041, 0) (false, 11310276995380) = (43757577941492, 0) := by decide +kernel

private theorem tr9_9 : directStep 277058280 26 (43757577941492, 0) (true, 36893352562236203702) = (125043740032146, 1) := by decide +kernel

private theorem tr9_10 : directStep 277058280 26 (125043740032146, 1) (false, 1307535010540394) = (66397208436116, 1) := by decide +kernel

private theorem tr9_11 : directStep 277058280 26 (66397208436116, 1) (true, 36883345847553591782) = (97304974677144, 0) := by decide +kernel

private theorem tr9_12 : directStep 277058280 26 (97304974677144, 0) (false, 63030812099294895) = (70799929692828, 0) := by decide +kernel

private theorem tr9_13 : directStep 277058280 26 (70799929692828, 0) (true, 36582154504257712592) = (9768912007838, 1) := by decide +kernel

private theorem tr9_14 : directStep 277058280 26 (9768912007838, 1) (false, 1206647803780373359) = (191336780849075, 1) := by decide +kernel

private theorem tr9_15 : directStep 277058280 26 (191336780849075, 1) (true, 33293508629471496032) = (23406960551157, 0) := by decide +kernel

private theorem tr9_16 : directStep 277058280 26 (23406960551157, 0) (false, 8037811822645051775) = (73059298783649, 1) := by decide +kernel

private theorem tr9_17 : directStep 277058280 26 (73059298783649, 1) (true, 24022556902268114432) = (101219057382375, 1) := by decide +kernel

private theorem tr9_18 : directStep 277058280 26 (101219057382375, 1) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr9_19 : directStep 277058280 26 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr9_20 : directStep 277058280 26 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr9_21 : directStep 277058280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer9 : wt ((2 ^ 277058345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 277058345 26 (by decide)]
  rw [show 277058345 - 65 = 277058280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr9_0, tr9_1, tr9_2, tr9_3, tr9_4, tr9_5, tr9_6, tr9_7, tr9_8, tr9_9, tr9_10, tr9_11, tr9_12, tr9_13, tr9_14, tr9_15, tr9_16, tr9_17, tr9_18, tr9_19, tr9_20, tr9_21]

private theorem tr14_0 : directStep 430148280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr14_1 : directStep 430148280 26 (0, 0) (true, 36893488147419103022) = (127466238073997, 0) := by decide +kernel

private theorem tr14_2 : directStep 430148280 26 (127466238073997, 0) (false, 20614) = (32295936637868, 0) := by decide +kernel

private theorem tr14_3 : directStep 430148280 26 (32295936637868, 0) (true, 36893488147417846382) = (9310285180533, 1) := by decide +kernel

private theorem tr14_4 : directStep 430148280 26 (9310285180533, 1) (false, 53327945) = (168978323596526, 1) := by decide +kernel

private theorem tr14_5 : directStep 430148280 26 (168978323596526, 1) (true, 36893488145746822412) = (190336988970144, 0) := by decide +kernel

private theorem tr14_6 : directStep 430148280 26 (190336988970144, 0) (false, 40171771629) = (90687537877437, 1) := by decide +kernel

private theorem tr14_7 : directStep 430148280 26 (90687537877437, 1) (true, 36893487391307918732) = (27388429482791, 0) := by decide +kernel

private theorem tr14_8 : directStep 430148280 26 (27388429482791, 0) (false, 11310276995380) = (34476793303367, 1) := by decide +kernel

private theorem tr14_9 : directStep 430148280 26 (34476793303367, 1) (true, 36893352562236203702) = (190009232499021, 1) := by decide +kernel

private theorem tr14_10 : directStep 430148280 26 (190009232499021, 1) (false, 1307535010540394) = (84958777712366, 0) := by decide +kernel

private theorem tr14_11 : directStep 430148280 26 (84958777712366, 0) (true, 36883345847553591782) = (50901051486519, 1) := by decide +kernel

private theorem tr14_12 : directStep 430148280 26 (50901051486519, 1) (false, 63030812099294895) = (117203852883453, 1) := by decide +kernel

private theorem tr14_13 : directStep 430148280 26 (117203852883453, 1) (true, 36582154504257712592) = (56172835198463, 0) := by decide +kernel

private theorem tr14_14 : directStep 430148280 26 (56172835198463, 0) (false, 1206647803780373359) = (79967365191575, 1) := by decide +kernel

private theorem tr14_15 : directStep 430148280 26 (79967365191575, 1) (true, 33293508629471496032) = (79091668379907, 1) := by decide +kernel

private theorem tr14_16 : directStep 430148280 26 (79091668379907, 1) (false, 8037811822645051775) = (156586360526774, 1) := by decide +kernel

private theorem tr14_17 : directStep 430148280 26 (156586360526774, 1) (true, 24022556902268114432) = (73376703468000, 0) := by decide +kernel

private theorem tr14_18 : directStep 430148280 26 (73376703468000, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr14_19 : directStep 430148280 26 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr14_20 : directStep 430148280 26 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr14_21 : directStep 430148280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer14 : wt ((2 ^ 430148345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 430148345 26 (by decide)]
  rw [show 430148345 - 65 = 430148280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr14_0, tr14_1, tr14_2, tr14_3, tr14_4, tr14_5, tr14_6, tr14_7, tr14_8, tr14_9, tr14_10, tr14_11, tr14_12, tr14_13, tr14_14, tr14_15, tr14_16, tr14_17, tr14_18, tr14_19, tr14_20, tr14_21]

private theorem tr15_0 : directStep 460766280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr15_1 : directStep 460766280 26 (0, 0) (true, 36893488147419103022) = (34658391692747, 1) := by decide +kernel

private theorem tr15_2 : directStep 460766280 26 (34658391692747, 1) (false, 20614) = (134384567657243, 1) := by decide +kernel

private theorem tr15_3 : directStep 460766280 26 (134384567657243, 1) (true, 36893488147417846382) = (102118131561783, 1) := by decide +kernel

private theorem tr15_4 : directStep 460766280 26 (102118131561783, 1) (false, 53327945) = (187539892872776, 0) := by decide +kernel

private theorem tr15_5 : directStep 460766280 26 (187539892872776, 0) (true, 36893488145746822412) = (88248357950769, 0) := by decide +kernel

private theorem tr15_6 : directStep 460766280 26 (88248357950769, 0) (false, 40171771629) = (81406753239312, 1) := by decide +kernel

private theorem tr15_7 : directStep 460766280 26 (81406753239312, 1) (true, 36893487391307918732) = (110915491225916, 1) := by decide +kernel

private theorem tr15_8 : directStep 460766280 26 (110915491225916, 1) (false, 11310276995380) = (71599931855867, 1) := by decide +kernel

private theorem tr15_9 : directStep 460766280 26 (71599931855867, 1) (true, 36893352562236203702) = (125043740032146, 0) := by decide +kernel

private theorem tr15_10 : directStep 460766280 26 (125043740032146, 0) (false, 1307535010540394) = (10712500607366, 1) := by decide +kernel

private theorem tr15_11 : directStep 460766280 26 (10712500607366, 1) (true, 36883345847553591782) = (41620266848394, 0) := by decide +kernel

private theorem tr15_12 : directStep 460766280 26 (41620266848394, 0) (false, 63030812099294895) = (126484637521578, 0) := by decide +kernel

private theorem tr15_13 : directStep 460766280 26 (126484637521578, 0) (true, 36582154504257712592) = (65453619836588, 1) := by decide +kernel

private theorem tr15_14 : directStep 460766280 26 (65453619836588, 1) (false, 1206647803780373359) = (135652073020325, 0) := by decide +kernel

private theorem tr15_15 : directStep 460766280 26 (135652073020325, 0) (true, 33293508629471496032) = (51249314465532, 0) := by decide +kernel

private theorem tr15_16 : directStep 460766280 26 (51249314465532, 0) (false, 8037811822645051775) = (17374590954899, 1) := by decide +kernel

private theorem tr15_17 : directStep 460766280 26 (17374590954899, 1) (true, 24022556902268114432) = (184746119125500, 0) := by decide +kernel

private theorem tr15_18 : directStep 460766280 26 (184746119125500, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr15_19 : directStep 460766280 26 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr15_20 : directStep 460766280 26 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr15_21 : directStep 460766280 26 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer15 : wt ((2 ^ 460766345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 460766345 26 (by decide)]
  rw [show 460766345 - 65 = 460766280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr15_0, tr15_1, tr15_2, tr15_3, tr15_4, tr15_5, tr15_6, tr15_7, tr15_8, tr15_9, tr15_10, tr15_11, tr15_12, tr15_13, tr15_14, tr15_15, tr15_16, tr15_17, tr15_18, tr15_19, tr15_20, tr15_21]

private theorem tr18_0 : directStep 552620280 27 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem tr18_1 : directStep 552620280 27 (0, 0) (true, 36893488147419103022) = (146027807350247, 0) := by decide +kernel

private theorem tr18_2 : directStep 552620280 27 (146027807350247, 0) (false, 20614) = (50857505914118, 1) := by decide +kernel

private theorem tr18_3 : directStep 552620280 27 (50857505914118, 1) (true, 36893488147417846382) = (185645193304908, 0) := by decide +kernel

private theorem tr18_4 : directStep 552620280 27 (185645193304908, 0) (false, 53327945) = (48328123300901, 1) := by decide +kernel

private theorem tr18_5 : directStep 552620280 27 (48328123300901, 1) (true, 36893488145746822412) = (171775419693894, 0) := by decide +kernel

private theorem tr18_6 : directStep 552620280 27 (171775419693894, 0) (false, 40171771629) = (53564399324937, 1) := by decide +kernel

private theorem tr18_7 : directStep 552620280 27 (53564399324937, 1) (true, 36893487391307918732) = (166600199054666, 1) := by decide +kernel

private theorem tr18_8 : directStep 552620280 27 (166600199054666, 1) (false, 11310276995380) = (182969347513367, 1) := by decide +kernel

private theorem tr18_9 : directStep 552620280 27 (182969347513367, 1) (true, 36893352562236203702) = (125043740032146, 1) := by decide +kernel

private theorem tr18_10 : directStep 552620280 27 (125043740032146, 1) (false, 1307535010540394) = (177766624093616, 1) := by decide +kernel

private theorem tr18_11 : directStep 552620280 27 (177766624093616, 1) (true, 36883345847553591782) = (13777912934019, 0) := by decide +kernel

private theorem tr18_12 : directStep 552620280 27 (13777912934019, 0) (false, 63030812099294895) = (154326991435953, 0) := by decide +kernel

private theorem tr18_13 : directStep 552620280 27 (154326991435953, 0) (true, 36582154504257712592) = (93295973750963, 1) := by decide +kernel

private theorem tr18_14 : directStep 552620280 27 (93295973750963, 1) (false, 1206647803780373359) = (107809719105950, 1) := by decide +kernel

private theorem tr18_15 : directStep 552620280 27 (107809719105950, 1) (true, 33293508629471496032) = (162618730123032, 0) := by decide +kernel

private theorem tr18_16 : directStep 552620280 27 (162618730123032, 0) (false, 8037811822645051775) = (184428714441149, 1) := by decide +kernel

private theorem tr18_17 : directStep 552620280 27 (184428714441149, 1) (true, 24022556902268114432) = (129061411296750, 0) := by decide +kernel

private theorem tr18_18 : directStep 552620280 27 (129061411296750, 0) (false, 13803759753640703999) = (8525008012499, 1) := by decide +kernel

private theorem tr18_19 : directStep 552620280 27 (8525008012499, 1) (true, 28140540110657503232) = (176334908124375, 0) := by decide +kernel

private theorem tr18_20 : directStep 552620280 27 (176334908124375, 0) (false, 2432902008176640000) = (0, 0) := by decide +kernel

private theorem tr18_21 : directStep 552620280 27 (0, 0) (false, 0) = (0, 0) := by decide +kernel

private theorem cer18 : wt ((2 ^ 552620345).descFactorial 21 / 194896477400625) % 2 = 0 := by
  rw [← directEval_eq 552620345 27 (by decide)]
  rw [show 552620345 - 65 = 552620280 by decide]
  simp only [word21, List.reverse_cons, List.reverse_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, tr18_0, tr18_1, tr18_2, tr18_3, tr18_4, tr18_5, tr18_6, tr18_7, tr18_8, tr18_9, tr18_10, tr18_11, tr18_12, tr18_13, tr18_14, tr18_15, tr18_16, tr18_17, tr18_18, tr18_19, tr18_20, tr18_21]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem cert21 (r : ℕ)
    (hr : r ∈ ([1496345, 32114345, 62732345, 154586345, 277058345, 430148345, 460766345, 552620345] : List ℕ)) :
    (Nat.digits 2 ((2 ^ r).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  change wt _ % 2 = 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cer0
  · exact cer1
  · exact cer2
  · exact cer5
  · exact cer9
  · exact cer14
  · exact cer15
  · exact cer18



end PascalColumn21

