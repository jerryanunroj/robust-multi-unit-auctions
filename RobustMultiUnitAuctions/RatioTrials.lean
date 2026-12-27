import RobustMultiUnitAuctions.RatioBounds

/-!
# Trial points for the ratios in Table 3 and Section 7.3

Each theorem encloses one maximin ratio in an interval of length about `10⁻⁵`. The trial points were found in floating point.
The proofs only check inequalities between rational numbers at these points, and the kernel evaluates them exactly.
-/

namespace RMUA.RatEval
open Set

theorem no_25_1 : (((563993/1000000 : ℚ) : ℝ) : EReal) < ratio (noReserve 8 1 ((1/4 : ℚ) : ℝ) 1) ∧
    ratio (noReserve 8 1 ((1/4 : ℚ) : ℝ) 1) < (((564006/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨no_lower (p := 74563563/1000000000) (by norm_num) (by norm_num)  (by decide +kernel),
    no_upper (p := 74563712/1000000000) (by norm_num) (by norm_num)  (by decide +kernel)⟩

theorem rand_25_1 : (((567691/1000000 : ℚ) : ℝ) : EReal) < ratio (randReserve 8 1 ((1/4 : ℚ) : ℝ) 1) ∧
    ratio (randReserve 8 1 ((1/4 : ℚ) : ℝ) 1) < (((567704/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨rand_lower (p := 79234615/1000000000) (by norm_num) (by norm_num) 4 3 (by decide +kernel),
    rand_upper (p := 79235090/1000000000) (by norm_num) (by norm_num) 4 3 (by decide +kernel)⟩

theorem no_25_4 : (((427262/1000000 : ℚ) : ℝ) : EReal) < ratio (noReserve 8 4 ((1/4 : ℚ) : ℝ) 1) ∧
    ratio (noReserve 8 4 ((1/4 : ℚ) : ℝ) 1) < (((427275/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨no_lower (p := 296155266/1000000000) (by norm_num) (by norm_num)  (by decide +kernel),
    no_upper (p := 296155858/1000000000) (by norm_num) (by norm_num)  (by decide +kernel)⟩

theorem rand_25_4 : (((462794/1000000 : ℚ) : ℝ) : EReal) < ratio (randReserve 8 4 ((1/4 : ℚ) : ℝ) 1) ∧
    ratio (randReserve 8 4 ((1/4 : ℚ) : ℝ) 1) < (((462807/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨rand_lower (p := 335214564/1000000000) (by norm_num) (by norm_num) 2 1 (by decide +kernel),
    rand_upper (p := 335216575/1000000000) (by norm_num) (by norm_num) 2 1 (by decide +kernel)⟩

theorem no_25_7 : (((340727/1000000 : ℚ) : ℝ) : EReal) < ratio (noReserve 8 7 ((1/4 : ℚ) : ℝ) 1) ∧
    ratio (noReserve 8 7 ((1/4 : ℚ) : ℝ) 1) < (((340740/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨no_lower (p := 644947863/1000000000) (by norm_num) (by norm_num)  (by decide +kernel),
    no_upper (p := 644949153/1000000000) (by norm_num) (by norm_num)  (by decide +kernel)⟩

theorem rand_25_7 : (((429537/1000000 : ℚ) : ℝ) : EReal) < ratio (randReserve 8 7 ((1/4 : ℚ) : ℝ) 1) ∧
    ratio (randReserve 8 7 ((1/4 : ℚ) : ℝ) 1) < (((429550/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨rand_lower (p := 717748325/1000000000) (by norm_num) (by norm_num) 2 0 (by decide +kernel),
    rand_upper (p := 717752631/1000000000) (by norm_num) (by norm_num) 2 0 (by decide +kernel)⟩

theorem no_5_1 : (((756136/1000000 : ℚ) : ℝ) : EReal) < ratio (noReserve 8 1 ((1/2 : ℚ) : ℝ) 1) ∧
    ratio (noReserve 8 1 ((1/2 : ℚ) : ℝ) 1) < (((756149/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨no_lower (p := 97489433/1000000000) (by norm_num) (by norm_num)  (by decide +kernel),
    no_upper (p := 97489628/1000000000) (by norm_num) (by norm_num)  (by decide +kernel)⟩

theorem no_5_4 : (((663580/1000000 : ℚ) : ℝ) : EReal) < ratio (noReserve 8 4 ((1/2 : ℚ) : ℝ) 1) ∧
    ratio (noReserve 8 4 ((1/2 : ℚ) : ℝ) 1) < (((663593/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨no_lower (p := 340774229/1000000000) (by norm_num) (by norm_num)  (by decide +kernel),
    no_upper (p := 340774911/1000000000) (by norm_num) (by norm_num)  (by decide +kernel)⟩

theorem rand_5_4 : (((665146/1000000 : ℚ) : ℝ) : EReal) < ratio (randReserve 8 4 ((1/2 : ℚ) : ℝ) 1) ∧
    ratio (randReserve 8 4 ((1/2 : ℚ) : ℝ) 1) < (((665159/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨rand_lower (p := 345301086/1000000000) (by norm_num) (by norm_num) 1 1 (by decide +kernel),
    rand_upper (p := 345303158/1000000000) (by norm_num) (by norm_num) 1 1 (by decide +kernel)⟩

theorem no_5_7 : (((590213/1000000 : ℚ) : ℝ) : EReal) < ratio (noReserve 8 7 ((1/2 : ℚ) : ℝ) 1) ∧
    ratio (noReserve 8 7 ((1/2 : ℚ) : ℝ) 1) < (((590226/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨no_lower (p := 694283162/1000000000) (by norm_num) (by norm_num)  (by decide +kernel),
    no_upper (p := 694284551/1000000000) (by norm_num) (by norm_num)  (by decide +kernel)⟩

theorem rand_5_7 : (((611337/1000000 : ℚ) : ℝ) : EReal) < ratio (randReserve 8 7 ((1/2 : ℚ) : ℝ) 1) ∧
    ratio (randReserve 8 7 ((1/2 : ℚ) : ℝ) 1) < (((611350/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨rand_lower (p := 718199537/1000000000) (by norm_num) (by norm_num) 1 0 (by decide +kernel),
    rand_upper (p := 718200973/1000000000) (by norm_num) (by norm_num) 1 0 (by decide +kernel)⟩

theorem opt_1_1 : (((503466/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 1 ((1/10 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 1 ((1/10 : ℚ) : ℝ) 1)) < (((503479/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 16340401/1000000000) (by norm_num) (by norm_num) 5 (by decide +kernel),
    opt_upper (x := 16340499/1000000000) (by norm_num) (by norm_num) 5 (by decide +kernel)⟩

theorem opt_1_2 : (((459771/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 2 ((1/10 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 2 ((1/10 : ℚ) : ℝ) 1)) < (((459784/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 33935709/1000000000) (by norm_num) (by norm_num) 4 (by decide +kernel),
    opt_upper (x := 33935912/1000000000) (by norm_num) (by norm_num) 4 (by decide +kernel)⟩

theorem opt_1_3 : (((425345/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 3 ((1/10 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 3 ((1/10 : ℚ) : ℝ) 1)) < (((425358/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 56908850/1000000000) (by norm_num) (by norm_num) 4 (by decide +kernel),
    opt_upper (x := 56909192/1000000000) (by norm_num) (by norm_num) 4 (by decide +kernel)⟩

theorem opt_1_4 : (((391498/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 4 ((1/10 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 4 ((1/10 : ℚ) : ℝ) 1)) < (((391511/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 86654851/1000000000) (by norm_num) (by norm_num) 3 (by decide +kernel),
    opt_upper (x := 86655371/1000000000) (by norm_num) (by norm_num) 3 (by decide +kernel)⟩

theorem opt_1_5 : (((358012/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 5 ((1/10 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 5 ((1/10 : ℚ) : ℝ) 1)) < (((358025/1000000 : ℚ) : ℝ) : EReal) :=
  mid_bounds (by norm_num) (by norm_num) 3 (by decide +kernel)

theorem opt_1_6 : (((334099/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 6 ((1/10 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 6 ((1/10 : ℚ) : ℝ) 1)) < (((334112/1000000 : ℚ) : ℝ) : EReal) :=
  mid_bounds (by norm_num) (by norm_num) 3 (by decide +kernel)

theorem opt_1_7 : (((316476/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 7 ((1/10 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 7 ((1/10 : ℚ) : ℝ) 1)) < (((316489/1000000 : ℚ) : ℝ) : EReal) :=
  mid_bounds (by norm_num) (by norm_num) 3 (by decide +kernel)

theorem opt_25_1 : (((655599/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 1 ((1/4 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 1 ((1/4 : ℚ) : ℝ) 1)) < (((655612/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 28396374/1000000000) (by norm_num) (by norm_num) 5 (by decide +kernel),
    opt_upper (x := 28396545/1000000000) (by norm_num) (by norm_num) 5 (by decide +kernel)⟩

theorem opt_25_2 : (((618257/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 2 ((1/4 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 2 ((1/4 : ℚ) : ℝ) 1)) < (((618270/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 55661795/1000000000) (by norm_num) (by norm_num) 4 (by decide +kernel),
    opt_upper (x := 55662129/1000000000) (by norm_num) (by norm_num) 4 (by decide +kernel)⟩

theorem opt_25_3 : (((587608/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 3 ((1/4 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 3 ((1/4 : ℚ) : ℝ) 1)) < (((587621/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 90406565/1000000000) (by norm_num) (by norm_num) 3 (by decide +kernel),
    opt_upper (x := 90407108/1000000000) (by norm_num) (by norm_num) 3 (by decide +kernel)⟩

theorem opt_25_4 : (((557076/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 4 ((1/4 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 4 ((1/4 : ℚ) : ℝ) 1)) < (((557089/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 134281213/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel),
    opt_upper (x := 134282019/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel)⟩

theorem opt_25_5 : (((522874/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 5 ((1/4 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 5 ((1/4 : ℚ) : ℝ) 1)) < (((522887/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 191378203/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel),
    opt_upper (x := 191379351/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel)⟩

theorem opt_25_6 : (((481407/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 6 ((1/4 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 6 ((1/4 : ℚ) : ℝ) 1)) < (((481420/1000000 : ℚ) : ℝ) : EReal) :=
  mid_bounds (by norm_num) (by norm_num) 2 (by decide +kernel)

theorem opt_25_7 : (((445734/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 7 ((1/4 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 7 ((1/4 : ℚ) : ℝ) 1)) < (((445747/1000000 : ℚ) : ℝ) : EReal) :=
  mid_bounds (by norm_num) (by norm_num) 2 (by decide +kernel)

theorem opt_5_1 : (((807944/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 1 ((1/2 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 1 ((1/2 : ℚ) : ℝ) 1)) < (((807957/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 41671504/1000000000) (by norm_num) (by norm_num) 4 (by decide +kernel),
    opt_upper (x := 41671754/1000000000) (by norm_num) (by norm_num) 4 (by decide +kernel)⟩

theorem opt_5_2 : (((783864/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 2 ((1/2 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 2 ((1/2 : ℚ) : ℝ) 1)) < (((783877/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 77924047/1000000000) (by norm_num) (by norm_num) 3 (by decide +kernel),
    opt_upper (x := 77924515/1000000000) (by norm_num) (by norm_num) 3 (by decide +kernel)⟩

theorem opt_5_3 : (((763318/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 3 ((1/2 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 3 ((1/2 : ℚ) : ℝ) 1)) < (((763331/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 122961192/1000000000) (by norm_num) (by norm_num) 3 (by decide +kernel),
    opt_upper (x := 122961929/1000000000) (by norm_num) (by norm_num) 3 (by decide +kernel)⟩

theorem opt_5_4 : (((742473/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 4 ((1/2 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 4 ((1/2 : ℚ) : ℝ) 1)) < (((742486/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 178518092/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel),
    opt_upper (x := 178519163/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel)⟩

theorem opt_5_5 : (((718730/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 5 ((1/2 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 5 ((1/2 : ℚ) : ℝ) 1)) < (((718743/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 248716554/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel),
    opt_upper (x := 248718046/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel)⟩

theorem opt_5_6 : (((688662/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 6 ((1/2 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 6 ((1/2 : ℚ) : ℝ) 1)) < (((688675/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 342868209/1000000000) (by norm_num) (by norm_num) 1 (by decide +kernel),
    opt_upper (x := 342870266/1000000000) (by norm_num) (by norm_num) 1 (by decide +kernel)⟩

theorem opt_5_7 : (((644234/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 7 ((1/2 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 7 ((1/2 : ℚ) : ℝ) 1)) < (((644247/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 487954340/1000000000) (by norm_num) (by norm_num) 1 (by decide +kernel),
    opt_upper (x := 487957267/1000000000) (by norm_num) (by norm_num) 1 (by decide +kernel)⟩

theorem half_2 : (((746340/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 2 1 ((1/2 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 2 1 ((1/2 : ℚ) : ℝ) 1)) < (((746353/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 233979412/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel),
    opt_upper (x := 233980816/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel)⟩

theorem half_64 : (((732597/1000000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 64 32 ((1/2 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 64 32 ((1/2 : ℚ) : ℝ) 1)) < (((732610/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨opt_lower (x := 182496606/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel),
    opt_upper (x := 182497701/1000000000) (by norm_num) (by norm_num) 2 (by decide +kernel)⟩

end RMUA.RatEval
