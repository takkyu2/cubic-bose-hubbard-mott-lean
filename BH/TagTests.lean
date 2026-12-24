module

public import BH.Pins

/-!
# Two-time tests and conditioning on the unmarked paths
-/

@[expose] public section
noncomputable section

/-!
## A quantitative entropy budget with the outside configuration fixed
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

def information (L N : ℕ) (g β s : ℝ) :=
  ∑ X : Fock L N, ∑ Y, column g (β-s) X Y * column g s X Y * Real.log (column g s X Y)

def informRate (g : ℝ) (u v : Field L N) (Y : Labels L N) :=
  (u Y * gen g Y v - v Y * gen g Y u) * Real.log (v Y) + u Y * gen g Y v

theorem inform_rate (L N : ℕ) (g β : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) β) :
    HasDerivAt (information L N g β)
      (∑ X : Fock L N, ∑ Y, informRate g (column g (β-s) X) (column g s X) Y) s := by
  refine HasDerivAt.fun_sum fun X _ => HasDerivAt.fun_sum fun Y _ => ?_
  have hv : HasDerivAt (fun t => column g t X Y) (gen g Y (column g s X)) s :=
    heatK_deriv g s Y X
  have hp := (column_pos g hs.1 X Y).ne'
  convert ((backward_deriv g β s X Y).mul hv).mul (hv.log hp) using 1
  simp only [Pi.mul_apply,informRate]
  field_simp
  ring

theorem inform_jump {v : Field L N} (hv : ∀ Y, 0 < v Y) (Y : Labels L N) (a : Axis) :
    jump Y a v * Real.log (v Y) - jump Y a (fun W => v W * Real.log (v W)) ≤
      2 * N * v Y - jump Y a v := by
  have h (W) : v W * (Real.log (v Y) - Real.log (v W)) ≤ v Y - v W := by
    have ht := Real.log_le_sub_one_of_pos (div_pos (hv Y) (hv W))
    rw [Real.log_div (hv _).ne' (hv _).ne'] at ht
    apply (mul_le_mul_of_nonneg_left ht (hv W).le).trans
    rw [mul_sub, mul_div_cancel₀ _ (hv W).ne',mul_one]
  rw [show 2 * N * v Y = ∑ _ : Fin N, 2 * v Y by simp; ring]
  simp only [jump,sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  linarith only [h (Y+delta i a),h (Y-delta i a)]

end

section

theorem inform_upper (g : ℝ) {u v : Field L N} (hu : ∀ Y, 0 < u Y) (hv : ∀ Y, 0 < v Y) :
    ∑ Y, informRate g u v Y ≤ (∑ Y, u Y * gen g Y v) +
      ∑ a, (2*N * (∑ Y, u Y * v Y) - ∑ Y, u Y * jump Y a v) := by
  let w := fun Y => v Y * Real.log (v Y)
  have he : ∀ Y, informRate g u v Y =
      (u Y * (gen g Y v * Real.log (v Y)) - gen g Y u * w Y) + u Y * gen g Y v :=
    fun Y => by unfold informRate w; ring
  simp_rw [he]
  rw [sum_add_distrib,add_comm, sum_sub_distrib,gen_symmetric,← sum_sub_distrib]
  apply add_le_add_right
  simp only [mul_sum,← sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset Axis))]
  apply sum_le_sum
  intro Y _
  have he' : u Y * (gen g Y v * Real.log (v Y)) - u Y * gen g Y w =
      ∑ a, u Y * (jump Y a v * Real.log (v Y) - jump Y a w) := by
    simp only [gen,← mul_sum,sum_sub_distrib,← sum_mul,w]
    ring
  rw [he']
  apply sum_le_sum
  intro a _
  exact (mul_le_mul_of_nonneg_left (inform_jump hv Y a) (hu Y).le).trans_eq (by ring)

theorem inform_slope (L N : ℕ) (g : ℝ) {β s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < β) :
    information L N g β t - information L N g β s ≤
      (Z L N g β * kinetic L N g β⁻¹ - (heat L N g β * H L N g).trace) * (t-s) := by
  have hb := hs.trans (hst.trans_lt ht)
  apply slope_bound hst
  intro x hx
  have h₀ := hs.trans_le hx.1
  have h₁ := hx.2.trans_lt ht
  refine ⟨_,inform_rate _ _ _ _ ⟨h₀,h₁⟩,?_⟩
  have h := sum_le_sum (s := univ) fun (X : Fock L N) _ => inform_upper g
    (column_pos g (sub_pos.mpr h₁) X) (column_pos g h₀ X)
  rw [sum_add_distrib,gen_energy,sum_comm (s := (univ : Finset (Fock L N))) (t := (univ : Finset Axis)),add_comm (-_ : ℝ)] at h
  apply h.trans_eq
  rw [kinetic,mul_sum,sub_eq_add_neg _ ((_ * _ : Op L N).trace)]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  have hj : (∑ X : Fock L N, ∑ Y, column g (β-x) X Y * jump Y a (column g x X)) =
      Z L N g β * avg g β⁻¹ (dia L N a) := by
    rw [← heat_avg g hb, ← innerK_heat g β x, innerK]
    simp_rw [jump_col]
    rfl
  rw [sum_sub_distrib,← mul_sum,columns_sum,hj]
  ring

end

section

theorem inform_defect (L N : ℕ) (g β s : ℝ) :
    defect L N g β s = information L N g β s - information L N g β (β-s) +
      (2*s-β) * (heat L N g β * H L N g).trace := by
  simp only [defect,information,sub_sub_cancel,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro X _
  exact sum_congr rfl fun Y _ => by unfold balance; ring

theorem defect_mono (L N : ℕ) (g : ℝ) {β s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < β) :
    defect L N g β t ≤ defect L N g β s := by
  apply sub_nonpos.mp
  rw [← zero_mul (t-s)]
  apply slope_bound hst
  intro x hx
  have hx' : x ∈ Set.Ioo (0:ℝ) β := ⟨hs.trans_le hx.1,hx.2.trans_lt ht⟩
  exact ⟨_,defect_deriv _ _ _ _ hx',(diss_le L N g β hx').trans
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (extra_nonneg _ _ _ _ _)))⟩

theorem inform_cost (L N : ℕ) (g : ℝ) {β s t : ℝ} (hs : 0 < s-t) (ht : 0 ≤ t)
    (hb : s < β) :
    information L N g β (s-t) - information L N g β s ≤
      defect L N g β (s-t) - defect L N g β s +
      t * (Z L N g β * kinetic L N g β⁻¹ + (heat L N g β * H L N g).trace) := by
  have he := inform_slope L N g (sub_pos.mpr hb) (sub_le_sub_left (sub_le_self s ht) β)
    (sub_lt_self _ hs)
  rw [inform_defect,inform_defect]
  linarith only [he]

end

section

variable {n : ℕ} {h g : ℝ}

def boltz (g s : ℝ) (X : Fock L N) (Y : Labels L N) :=
  (B L N * bare L N g s) Y X

def joint (g β s : ℝ) (X : Fock L N) (Y : Labels L N) :=
  boltz g (β-s) X Y * boltz g s X Y

def recordLog (L N : ℕ) (g β s : ℝ) :=
  ∑ X : Fock L N, ∑ Y, joint g β s X Y * Real.log (boltz g s X Y)

theorem boltz_col (g s : ℝ) (X : Fock L N) (Y : Labels L N) :
    boltz g s X Y = Real.exp (-s*(6*N)) * column g s X Y := by
  rw [boltz,bare,ext_thermal,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem boltz_pos (g : ℝ) {s : ℝ} (hs : 0 < s) (X : Fock L N) (Y : Labels L N) :
    0 < boltz g s X Y := by
  rw [boltz_col]
  exact mul_pos (Real.exp_pos _) (column_pos _ hs _ _)

theorem joint_col (g β s : ℝ) (X : Fock L N) (Y : Labels L N) :
    joint g β s X Y = Real.exp (-β*(6*N)) * (column g (β-s) X Y * column g s X Y) := by
  rw [joint,boltz_col,boltz_col,mul_mul_mul_comm,← Real.exp_add,
    show -(β-s)*(6*N) + -s*(6*N) = -β*(6*N) by ring]

theorem joint_sum (L N : ℕ) (g β s : ℝ) :
    ∑ X : Fock L N, ∑ Y, joint g β s X Y = sectorZ L N g β := by
  simp only [joint_col,← mul_sum,columns_sum,sectorZ,ext_total]

theorem record_expand (L N : ℕ) (g β : ℝ) {s : ℝ} (hs : 0 < s) :
    recordLog L N g β s = Real.exp (-β*(6*N)) *
      (information L N g β s + Z L N g β * (-s*(6*N))) := by
  simp only [recordLog,joint_col,boltz_col,Real.log_mul (Real.exp_pos _).ne'
    (column_pos _ hs _ _).ne',Real.log_exp,← mul_sum,mul_assoc]
  simp only [← mul_assoc,mul_add,sum_add_distrib,← sum_mul,columns_sum,information]
  ring

theorem kinetic_split (L N : ℕ) (g : ℝ) {β : ℝ} (hb : 0 < β) :
    avg g β⁻¹ (H L N g) + 6*N =
      kinetic L N g β⁻¹ + g * testAvg g β 0 (pairs (L := L) (N := N)) := by
  rw [testAvg,ext_state _ _ _ hb]
  change _ = _ + g * avg g β⁻¹ (diagonal pairs)
  rw [← avg_smul,← diagonal_smul,H,avg_sub,avg_sum,kinetic,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  change avg g β⁻¹ (diagonal (g • (@pairs L N))) - _ + _ = _
  ring

end

section

variable {n : ℕ} {h g : ℝ}

def infoBill (L N : ℕ) (g β s t : ℝ) :=
  recordLog L N g β (s-t) + recordLog L N g β (β-s-t) -
    recordLog L N g β s - recordLog L N g β (β-s) -
    (t + t) * g * (sectorZ L N g β * testAvg g β 0 (pairs (L := L) (N := N)))

theorem info_bill (L N : ℕ) (g : ℝ) {β s t : ℝ} (hs : 0 < s-t) (ht : 0 ≤ t)
    (hb : 0 < β-s-t) :
    infoBill L N g β s t ≤ Real.exp (-β*(6*N)) *
      (defect L N g β (s-t) + defect L N g β (β-s-t) +
        4*t*(Z L N g β * kinetic L N g β⁻¹)) := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < β-s := by linarith
  have hp : 0 < β := by linarith
  have h₁ := inform_cost L N g hs ht (sub_pos.mp ht')
  have h₂ := inform_cost L N g hb ht (sub_lt_self _ hs')
  rw [defect_symm] at h₂
  rw [heat_avg g hp] at h₁ h₂
  have hk := kinetic_split L N g hp
  rw [infoBill,record_expand L N g β hs,record_expand L N g β hb,record_expand L N g β hs',
    record_expand L N g β ht',sectorZ,ext_total]
  apply le_trans (b := Real.exp (-β*(6*N)) * (information L N g β (s-t) +
    information L N g β (β-s-t) - information L N g β s - information L N g β (β-s) +
    2*t*Z L N g β * (kinetic L N g β⁻¹ - avg g β⁻¹ (H L N g))))
  · exact le_of_eq (by linear_combination 2*t*Z L N g β*Real.exp (-β*(6*N)) * hk)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith only [h₁,h₂]

theorem Scale.information (s : Scale L N g h) {β x : ℝ} (hx : 2*h^2 ≤ x) (hb : 2*h^2 ≤ β-x) :
    infoBill L N g β x (innerTick h) ≤ 16*g*N * sectorZ L N g β := by
  have hp := pow_pos s.pos 2
  have hh : innerTick h = h^2/8 := by unfold innerTick; ring
  have hi : 0 < innerTick h := by linarith
  have h₁ := defect_mono L N g hp (by linarith : h^2 ≤ x - innerTick h) (by linarith : x-innerTick h < β)
  have h₂ := defect_mono L N g hp (by linarith : h^2 ≤ β-x - innerTick h) (by linarith : β-x-innerTick h < β)
  have h₃ := s.defect (by linarith : h^2 < β)
  apply (info_bill L N g (by linarith : 0 < x-innerTick h) hi.le (by linarith : 0 < β-x-innerTick h)).trans
  rw [sectorZ,ext_total,mul_left_comm ((16:ℝ)*g*N) (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h₄ := mul_le_mul_of_nonneg_left (s.kinetic_thermal (by linarith : h^2 ≤ β)).1
    (mul_nonneg hp.le (Z_strict L N g β).le)
  rw [hh] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃,h₄,congrArg (fun r => Z L N g β*r) s.rescaled]

end

end BH

end

/-!
## Lower deviations of the supply with two outer pins
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

def lostAt (h : ℝ) (x y z : Site L) :=
  powerWeight (cloud L h) y * failure h x z

def donor (h : ℝ) (x y z : Site L) :=
  powerWeight (cloud L h) y * (1 - failure h x z)

theorem donor_range (h : ℝ) (x y z : Site L) :
    0 ≤ donor h x y z ∧ donor h x y z ≤ 1 := by
  have hc := cloud_unit h y
  exact ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (failure_range h x z).2),
    (mul_le_of_le_one_left (sub_nonneg.mpr (failure_range h x z).2)
      (pow_le_one₀ hc.1 hc.2)).trans (sub_le_self _ (failure_range h x z).1)⟩

theorem donor_add (h : ℝ) (x y z : Site L) :
    donor h x y z + lostAt h x y z = powerWeight (cloud L h) y := by
  unfold donor lostAt
  ring

def penalty (h : ℝ) (x y z : Site L) := lostAt h x y z / 10^6

def feeProfile (L : ℕ) (h : ℝ) : Landscape L :=
  fun y => 1001/10^9 * powerWeight (cloud L h) y

def lossAdd (h : ℝ) (x y z : Site L) :=
  feeProfile L h y * (failure h x z + 1/10^8)

theorem fee_nn (h : ℝ) (y : Site L) : 0 ≤ feeProfile L h y :=
  mul_nonneg (by norm_num) (sq_nonneg _)

theorem lossAdd_nn (h : ℝ) (x y z : Site L) : 0 ≤ lossAdd h x y z :=
  mul_nonneg (fee_nn _ _) (add_nonneg (failure_range _ _ _).1 (by norm_num))

theorem loss_fee (h : ℝ) (x y z : Site L) :
    Real.exp (penalty h x y z) ≤ 1 + lossAdd h x y z := by
  have he : 0 ≤ lostAt h x y z := mul_nonneg (sq_nonneg _) (failure_range _ _ _).1
  have hf : lostAt h x y z ≤ 1 :=
    (mul_le_of_le_one_left (failure_range _ _ _).1
      (pow_le_one₀ (cloud_unit _ _).1 (cloud_unit _ _).2)).trans (failure_range _ _ _).2
  have hh : Real.exp (penalty h x y z) ≤ 1001/1000 := by
    apply (Real.exp_le_exp.mpr (by unfold penalty;linarith only [hf] :
      penalty h x y z ≤ 1/10^6)).trans
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-penalty h x y z))
    (Real.exp_pos (penalty h x y z)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hu
  have hr := mul_le_mul_of_nonneg_left hh he
  unfold penalty at *
  unfold lostAt lossAdd feeProfile at *
  linarith only [hu,hr,show 0 ≤ powerWeight (cloud L h) y from sq_nonneg _]

end

section

theorem fee_mass {h : ℝ} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) :
    orbMass (viaKernel (largeTick h) (lossAdd (L := L) h)) ≤ 296/10^10*h^3 := by
  have he (x z : Site L) :
      viaKernel (largeTick h) (lossAdd h) x z =
      1001/10^9 * (broadBody h x z * failure h x z + broadBody h x z * (1/10^8)) := by
    simp only [viaKernel,of_apply,broadBody,Finset.sum_mul,← sum_add_distrib,Finset.mul_sum]
    exact sum_congr rfl fun y _ => by
      rw [weightedBody,walk_symm _ y x,lossAdd,feeProfile]
      ring
  simp only [orbMass,he,← Finset.mul_sum,sum_add_distrib,← sum_mul]
  linarith only [failure_cost hh hl, broad_total L hh hl,pow_nonneg (by linarith only [hh] : 0 ≤ h) 3]

theorem Scale.fee_limit {g h : ℝ} (s : Scale L N g h) (hl : 512*h ≤ L+3) :
    Real.exp (paddedDuration (h^2/25) (largeTick h) * slabEnergy L N g) *
      orbMass (viaKernel (largeTick h) (lossAdd (L := L) h)) ≤ 67/10^8*h^3 := by
  have he : Real.exp (paddedDuration (h^2/25) (largeTick h) * slabEnergy L N g) ≤ 45/2 := by
    apply le_trans (le_highExp 3 (x := 111/1000) (by norm_num) (by norm_num) ?_)
    · norm_num [highExp,lowExp]
    rw [paddedDuration,largeTick,slabEnergy]
    linarith only [s.identity]
  apply (mul_le_mul_of_nonneg_left (fee_mass s.size hl) (Real.exp_pos _).le).trans
  linarith only [mul_le_mul_of_nonneg_right he (pow_pos s.pos 3).le,pow_pos s.pos 3]

end

section

def healingCount (L N : ℕ) (h : ℝ) := rho L N*h^3

theorem Scale.bulk_floor {g h : ℝ} (s : Scale L N g h) : 38*10^10 ≤ healingCount L N h := by
  have hu : g*rho L N ≤ 2/2^26 := by
    linarith only [s.small,mul_le_mul_of_nonneg_left s.density s.coupling.le]
  have hh : 5700 ≤ h := by
    apply le_of_sq_le_sq _ s.pos.le
    linarith only [s.identity,mul_le_mul_of_nonneg_right hu (sq_nonneg h)]
  unfold healingCount
  have hp := mul_nonneg s.ρ.le (pow_pos s.pos 3).le
  linarith only [hh,s.higher,mul_le_mul_of_nonneg_left s.small hp]

variable {ι Ω T : Type} [Fintype Ω] [Fintype T]
  {g h β : ℝ} {I : Finset ι} {c : ι → Site L} {n : ℕ}

theorem Scale.outer_loss (s : Scale L N g h) (hl : 512*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (hn : n ≤ L+3) (hk : 8*h ≤ n) (hm : n ≤ 50*h)
    (hs : Separated I c n) (S : Segment L Ω) (D : Segment L T)
    (hS : S.single (fun _ => 1) = walk L (largeTick h))
    (hD : D.single (fun _ => 1) = walk L (largeTick h))
    (hc : (S.link D).controlled N g (largeTick h+largeTick h) 2) :
    (S.link D).closed (bare L N g (β-(largeTick h+largeTick h)))
      (fun A => if 76/10^8 * (healingCount L N h * I.card) ≤
        ∑ i, S.via D (theirTriple I c (penalty h)) (A i) then 1 else 0) ≤
      2 * sectorZ L N g β * Real.exp (4-6/10^8*healingCount L N h*I.card) := by
  have hp := s.pos
  have ht : 0 < largeTick h := by unfold largeTick; positivity
  have ht' : 2*paddedDuration (h^2/25) (largeTick h) ≤ β := by
    unfold paddedDuration largeTick
    linarith only [hb,sq_nonneg h]
  let p := fun x => 2*feeProfile L h x
  have hu (x y z : Site L) : p y ≤ 10^12*lossAdd h x y z := by
    unfold p lossAdd
    linarith only [fee_nn h y,mul_nonneg (fee_nn h y) (failure_range h x z).1]
  have hv (x y z : Site L) : lossAdd h x y z ≤ p y := by
    unfold p lossAdd
    linarith only [fee_nn h y,mul_le_mul_of_nonneg_left (failure_range h x z).2 (fee_nn h y)]
  have hw (x) (h' : p x ≠ 0) : Zone 0 n x :=
    cloud_support s.size hk _ (fun he => h' (by simp [p,feeProfile,powerWeight,he]))
  have hd (x y z : Site L) (h' : penalty h x y z ≠ 0) : Zone 0 n y :=
    cloud_support s.size hk _ (fun he => h' (by simp [penalty,lostAt,powerWeight,he]))
  apply (s.via_tail (by linarith only [hp,hl]) hb ht ht' le_rfl hn hk hm hs
    (lossAdd_nn h) (s.fee_limit hl) (by linarith only [pow_pos hp 3])
    p (fun x => mul_nonneg (by norm_num) (fee_nn h x)) hw hu hv S D hS hD
    (by norm_num) hc hd (loss_fee h) _).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (sector_pos _ _ _ _).le)
  apply Real.exp_le_exp.mpr
  have hx := mul_le_mul_of_nonneg_right s.bulk_floor (Nat.cast_nonneg (α := ℝ) I.card)
  unfold healingCount at *
  linarith only [hx,Nat.cast_nonneg (α := ℝ) I.card]

end

section

variable {ι Ω T : Type}

def stockSum (I : Finset ι) (c : ι → Site L) (h : ℝ) (m : Fock L N) :=
  ∑ i ∈ I, countW (powerWeight (relocation (c i) (cloud L h))) m

theorem Segment.donor_eq (I : Finset ι) (c : ι → Site L) (h : ℝ)
    (S : Segment L Ω) (D : Segment L T) (A : Family (Ω × T) N) :
    (∑ i, S.via D (theirTriple I c (donor h)) (A i)) +
    10^6 * (∑ i, S.via D (theirTriple I c (penalty h)) (A i)) =
      stockSum I c h (pack (S.joint A)) := by
  simp only [stockSum,count_labels,Segment.via,theirTriple,Finset.mul_sum,← sum_add_distrib]
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  unfold penalty
  rw [mul_div_cancel₀ _ (by norm_num : (10:ℝ)^6 ≠ 0),donor_add]
  rfl

theorem Segment.donor_split (I : Finset ι) (c : ι → Site L) (h : ℝ)
    (S : Segment L Ω) (D : Segment L T) (A : Family (Ω × T) N) :
    (if (∑ i, S.via D (theirTriple I c (donor h)) (A i)) ≤
         94/100 * (healingCount L N h * I.card) then (1:ℝ) else 0) ≤
    (if stockSum I c h (pack (S.joint A)) ≤
        17/10 * (healingCount L N h * I.card) then (1:ℝ) else 0) +
    (if 76/10^8 * (healingCount L N h * I.card) ≤
        ∑ i, S.via D (theirTriple I c (penalty h)) (A i) then 1 else 0) := by
  split_ifs <;> first | norm_num1; done | linarith [S.donor_eq I c h D A]

theorem probability_diag (g : ℝ) {β : ℝ} (hb : 0 < β) (E : Fock L N → Prop) :
    testAvg g β 0 (fun m => if E m then 1 else 0) = canonicalProb g β⁻¹ E := by
  rw [testAvg_diag,ext_state _ _ _ hb]
  simp [canonicalProb]

end

section

variable {ι : Type} {Ω T : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Fintype (T n)]
    {g h β : ℝ} {I : Finset ι} {c : ι → Site L} {r : ℕ}
    {S : (m : ℕ) → Segment L (Ω m)} {D : (m : ℕ) → Segment L (T m)}

theorem Scale.pin_stock (s : Scale L N g h) (hl : 512*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (hr : 8*h ≤ r) (hs : Separated I c (r+1))
    (hS : Approaches S g (largeTick h)) (hD : Approaches D g (largeTick h)) :
    ∀ᶠ m in atTop,
      ((S m).link (D m)).closed (bare L N g (β-(largeTick h+largeTick h)))
        (fun A => if stockSum I c h (pack ((S m).joint A)) ≤
        17/10 * (healingCount L N h * I.card) then 1 else 0) ≤
      2 * sectorZ L N g β * Real.exp (4-6/10^8*healingCount L N h*I.card) := by
  let E := fun m : Fock L N => stockSum I c h m ≤ 17/10 * (healingCount L N h * I.card)
  have he : canonicalProb g β⁻¹ E ≤ Real.exp (4-6/10^8*healingCount L N h*I.card) := by
    have hv := s.cloud_shortage hl hb I c hr hs
    rw [show (17/10:ℝ)*(rho L N*h^3)*I.card = 17/10*(healingCount L N h*I.card)
      by rw [healingCount,mul_assoc]] at hv
    apply hv.trans
    apply Real.exp_le_exp.mpr
    unfold healingCount
    linarith only [mul_nonneg (mul_nonneg s.ρ.le (pow_pos s.pos 3).le)
      (Nat.cast_nonneg (α := ℝ) I.card)]
  have ht := pin_limit hS hD β (fun m => if E m then (1:ℝ) else 0)
  rw [probability_diag _ (by have hh := s.pos;exact lt_of_lt_of_le (by positivity) hb)] at ht
  have hz := sector_pos L N g β
  have hw := mul_le_mul_of_nonneg_left he hz.le
  have hb' := hw.trans_lt (lt_mul_of_one_lt_left (mul_pos hz (Real.exp_pos _))
    (by norm_num : (1:ℝ)<2))
  rw [← mul_assoc] at hb'
  exact ht.eventually (eventually_le_nhds hb')

end

section

variable {ι : Type} {Ω T : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Fintype (T n)]
    {g h β : ℝ} {I : Finset ι} {c : ι → Site L} {r : ℕ}
    {S : (m : ℕ) → Segment L (Ω m)} {D : (m : ℕ) → Segment L (T m)}

theorem Scale.donor_supply (s : Scale L N g h) (hl : 512*h ≤ L+3)
    (hb : 2^18*h^2 ≤ β) (hr : 8*h ≤ r) (hr' : r+1 ≤ 50*h)
    (hs : Separated I c (r+1))
    (hS : Approaches S g (largeTick h)) (hD : Approaches D g (largeTick h))
    (hS' : ∀ᶠ m in atTop, (S m).single (fun _ => 1) = walk L (largeTick h))
    (hD' : ∀ᶠ m in atTop, (D m).single (fun _ => 1) = walk L (largeTick h)) :
    ∀ᶠ m in atTop,
      ((S m).link (D m)).closed (bare L N g (β-(largeTick h+largeTick h)))
        (fun A => if (∑ i, (S m).via (D m) (theirTriple I c (BH.donor h)) (A i)) ≤
          94/100 * (healingCount L N h * I.card) then 1 else 0) ≤
      4 * sectorZ L N g β * Real.exp (4-6/10^8*healingCount L N h*I.card) := by
  have hp := s.pos
  have ht : 0 < largeTick h := by unfold largeTick; positivity
  have ho : largeTick h + largeTick h < β := by
    unfold largeTick
    linarith only [hb,pow_pos hp 2]
  have hn : r+1 ≤ L+3 := by
    exact_mod_cast (show (r:ℝ)+1 ≤ L+3 by linarith only [hr',hl,hp])
  have hk : 8*h ≤ ↑(r+1:ℕ) := hr.trans (by simp)
  have hm : ↑(r+1:ℕ) ≤ 50*h := by push_cast;exact hr'
  filter_upwards [s.pin_stock hl hb hr hs hS hD, hS',hD',
    (hS.link hD).controls (add_pos ht ht) N (by norm_num : (1:ℝ)<2)] with m h₁ ha hd hc
  have h₂ := s.outer_loss hl hb hn hk hm hs (S m) (D m) ha hd hc
  have h₃ := (add_le_add h₁ h₂).trans_eq (show _ = 4 * sectorZ L N g β *
    Real.exp (4-6/10^8*healingCount L N h*I.card) by ring)
  apply le_trans _ h₃
  rw [Segment.closed,Segment.closed,Segment.closed,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((S m).donor_split I c h (D m) a)
    (mul_nonneg (Segment.value_nn _ _) (closure_pos g (sub_pos.mpr ho) _ _).le)

end

end BH

end

/-!
## Reversed trajectory ensembles and independent auxiliary marks
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

namespace Segment

variable {Ω : Type} (S : Segment L Ω)

def reverse : Segment L Ω where
  src := S.dst
  dst := S.src
  w := S.w
  cost := S.cost
  nonneg := S.nonneg
  repels := S.repels

theorem reverse_fixed (a : Family Ω N) (X Y : Labels L N) :
    S.reverse.fixed a X Y = S.fixed a Y X := by
  unfold fixed
  change (if X = S.finish a ∧ Y = S.start a then S.value a else 0) = _
  simp only [and_comm (a := X = S.finish a)]

variable [Fintype Ω]

theorem reverse_measure (F : Family Ω N → ℝ) :
    S.reverse.measure N F = (S.measure N F)ᵀ := by
  ext X Y
  simp only [transpose_apply,measure_apply,reverse_fixed]

theorem reverse_matrix (N : ℕ) :
    S.reverse.matrix N = (S.matrix N)ᵀ := by
  simpa only [measure_base] using S.reverse_measure (N := N) (fun _ => 1)

theorem reverse_single (f : Ω → ℝ) :
    S.reverse.single f = (S.single f)ᵀ := by
  ext x y
  simp only [transpose_apply,single,of_apply]
  apply sum_congr rfl
  intro a _
  change (if x = S.dst a ∧ y = S.src a then f a * S.w a else 0) = _
  simp only [trialPath,and_comm (a := x = S.dst a)]

theorem reverse_walk {t : ℝ} (he : S.single (fun _ => 1) = walk L t) :
    S.reverse.single (fun _ => 1) = walk L t := by
  rw [reverse_single,he]
  ext
  exact walk_symm _ _ _

omit [Fintype Ω] in
def fork := S.link S.reverse

omit [Fintype Ω] in
theorem fork_weight (a b : Ω) :
    S.fork.w (a,b) = if S.dst a = S.dst b then S.w a * S.w b else 0 := rfl

omit [Fintype Ω] in
theorem fork_pair {x z : Site L} (a b : Ω) (f : Triple L) :
    S.fork.trialPath (S.via S.reverse f) x z (a,b) =
      ∑ y, S.trialPath (fun _ => 1) x y a * S.trialPath (fun _ => 1) z y b * f x y z := by
  change (if x = S.src a ∧ z = S.src b then
    f (S.src a) (S.dst a) (S.src b) * (if S.dst a = S.dst b then S.w a * S.w b else 0) else 0) = _
  simp only [trialPath,one_mul]
  by_cases hx : x = S.src a
  · by_cases hz : z = S.src b
    · simp only [hx,hz,true_and,ite_true,ite_mul,zero_mul]
      simp
      split_ifs <;> ring
    simp [hz]
  simp [hx]

end Segment

theorem Approaches.reverse {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {S : ∀ n, Segment L (Ω n)} {g t : ℝ} (hs : Approaches S g t) :
    Approaches (fun n => (S n).reverse) g t := by
  intro N x y
  simp only [Segment.reverse_matrix,transpose_apply]
  convert hs N y x using 1
  congr 1
  exact (congrFun (congrFun (paths_symm L N g t) x) y).symm

end

section

/-- Auxiliary marks on individual paths. The unused probability is assigned to `none`. -/
structure Dye (Ω ι : Type) [Fintype ι] where
  tint : Ω → ι → ℝ
  nn : ∀ a i, 0 ≤ tint a i
  cap : ∀ a, ∑ i, tint a i ≤ 1

variable {Ω ι : Type} [Fintype ι]

def Dye.law (D : Dye Ω ι) (a : Ω) : Option ι → ℝ
  | none => 1 - ∑ i, D.tint a i
  | some i => D.tint a i

theorem Dye.law_nn (D : Dye Ω ι) (a : Ω) (i : Option ι) : 0 ≤ D.law a i := by
  cases i
  · exact sub_nonneg.mpr (D.cap _)
  exact D.nn _ _

theorem Dye.law_one (D : Dye Ω ι) (a : Ω) : ∑ i, D.law a i = 1 := by
  rw [Fintype.sum_option]; simp [law]

namespace Segment

variable (S : Segment L Ω) (D : Dye Ω ι)

def dye : Segment L (Ω × Option ι) where
  src a := S.src a.1
  dst a := S.dst a.1
  w a := S.w a.1 * D.law a.1 a.2
  cost a b := S.cost a.1 b.1
  nonneg _ := mul_nonneg (S.nonneg _) (D.law_nn _ _)
  repels _ _ := S.repels _ _

theorem dye_family (A : Family Ω N) (Y : Family (Option ι) N) (M : Op L N) :
    (S.dye D).massAt M (fun i => (A i,Y i)) =
    S.massAt M A * ∏ i, D.law (A i) (Y i) := by
  simp only [massAt,value,dye,prod_mul_distrib]
  change (∏ i, S.w (A i)) * (∏ i, D.law (A i) (Y i)) * Real.exp (-pairSum S.cost A) *
      closure M (S.finish A) (S.start A) = _
  ring

variable [Fintype Ω]

theorem dye_closed (M : Op L N) (F : Family Ω N → ℝ) :
    (S.dye D).closed M (fun A => F (Prod.fst ∘ A)) = S.closed M F := by
  rw [closed,← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin N)
    (fun _ => Ω) (fun _ => Option ι)).symm,Fintype.sum_prod_type,closed]
  apply sum_congr rfl
  intro A _
  change (∑ Y : Family (Option ι) N, F A * (S.dye D).massAt M (fun i => (A i,Y i))) = _
  simp only [dye_family,← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i u => D.law (A i) u)]
  simp only [Dye.law_one,prod_const_one,mul_one]

theorem dye_chance (M : Op L N) (E : Family Ω N → Prop) :
    chance ((S.dye D).massAt M) (fun A => E (Prod.fst ∘ A)) =
    chance (S.massAt M) E := by
  simpa only [closed,chance,ite_mul,one_mul,zero_mul] using
    S.dye_closed D M (fun A => if E A then (1:ℝ) else 0)

theorem dye_total (M : Op L N) :
    (∑ A, (S.dye D).massAt M A) = ∑ A, S.massAt M A := by
  simpa only [closed,one_mul] using S.dye_closed D M (fun _ => 1)

end Segment

end

end BH

end

/-!
## Resolving an exterior arc at the observation time
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]

namespace Segment

variable (S : Segment L Ω)

def weighed (R Q : Field L N) (A : Family Ω N) :=
  S.value A * R (S.start A) * Q (S.finish A)

omit [Fintype Ω] in
theorem weighed_nn {R Q : Field L N} (hr : ∀ X, 0 ≤ R X) (hq : ∀ X, 0 ≤ Q X)
    (A : Family Ω N) : 0 ≤ S.weighed R Q A :=
  mul_nonneg (mul_nonneg (S.value_nn _) (hr _)) (hq _)

theorem dye_weighed (D : Dye Ω ι) (R Q : Field L N) (f : Family Ω N → ℝ) :
    (∑ A, f (Prod.fst ∘ A) * (S.dye D).weighed R Q A) =
      ∑ A, f A * S.weighed R Q A := by
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin N)
    (fun _ => Ω) (fun _ => Option ι)).symm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro A _
  change (∑ Y : Family (Option ι) N, f A * (S.dye D).weighed R Q (fun i => (A i,Y i))) = _
  have he (Y : Family (Option ι) N) :
      f A * (S.dye D).weighed R Q (fun i => (A i,Y i)) =
      f A * S.weighed R Q A * ∏ i, D.law (A i) (Y i) := by
    simp only [weighed,value,dye,prod_mul_distrib]
    change f A * ((∏ i, S.w (A i)) * (∏ i, D.law (A i) (Y i)) * Real.exp (-pairSum S.cost A) *
      R (S.start A) * Q (S.finish A)) = _
    ring
  simp_rw [he,← mul_sum]
  rw [← Fintype.prod_sum (fun i u => D.law (A i) u)]
  simp only [Dye.law_one,prod_const_one,mul_one]

def arrive (R : Field L N) (A : Family Ω N) (Y : Labels L N) :=
  if Y = S.finish A then S.value A * R (S.start A) else 0

theorem arrive_sum (R : Field L N) (Y : Labels L N) :
    ∑ A, S.arrive R A Y = ((S.matrix N)ᵀ *ᵥ R) Y := by
  simp only [Matrix.mulVec,dotProduct,transpose_apply,matrix,of_apply,sum_mul]
  rw [sum_comm (s := (univ : Finset (Labels L N)))]
  apply sum_congr rfl
  intro A _
  simp [fixed,ite_and,ite_mul,arrive]

omit [Fintype Ω] in
theorem fork_arrival (R Q : Field L N) (A B : Family Ω N) (Y : Labels L N) :
    (if Y = S.finish A then S.fork.weighed R Q (fun i => (A i,B i)) else 0) =
      S.arrive R A Y * S.arrive Q B Y := by
  rw [weighed,fork,link_value]
  change (if Y = S.finish A then (if S.finish A = S.finish B then S.value A * S.value B
    else 0) * R (S.start A) * Q (S.start B) else 0) = _
  simp only [arrive]
  split_ifs <;> first | ring1 | solve_by_elim | grind

end Segment

end

section

variable {Ω : Type} [Fintype Ω]

namespace Segment

variable (S : Segment L Ω)

def centerAt (A : Family (Ω × Ω) N) := S.finish (Prod.fst ∘ A)

omit [Fintype Ω] in
theorem arrive_expand (R : Field L N) (A : Family Ω N) (Y : Labels L N) :
    S.arrive R A Y = ∑ X, S.fixed A X Y * R X := by
  simp [arrive,fixed,ite_and,ite_mul]

theorem fork_sum (R Q : Field L N) (f : Labels L N → Labels L N → Labels L N → ℝ) :
    (∑ A, f (S.fork.start A) (S.centerAt A) (S.fork.finish A) * S.fork.weighed R Q A) =
      ∑ Y, ∑ X, ∑ W, f X Y W * (S.matrix N X Y * R X) * (S.matrix N W Y * Q W) := by
  let r := fun (A : Family Ω N) (B : Family Ω N) => fun (i : Fin N) => (A i,B i)
  have he (A B : Family Ω N) :
      f (S.fork.start (r A B)) (S.centerAt (r A B)) (S.fork.finish (r A B)) *
      S.fork.weighed R Q (r A B) =
      ∑ Y, ∑ X, ∑ W, f X Y W * (S.fixed A X Y * R X) * (S.fixed B W Y * Q W) := by
    have ha (Y) : (∑ X, ∑ W, f X Y W * (S.fixed A X Y * R X) * (S.fixed B W Y * Q W)) =
        f (S.start A) Y (S.start B) * (S.arrive R A Y * S.arrive Q B Y) := by
      simp [arrive,fixed,ite_and,ite_mul,mul_ite]
      ring_nf
    simp_rw [ha,← fork_arrival]
    simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    rfl
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin N)
    (fun _ => Ω) (fun _ => Ω)).symm,Fintype.sum_prod_type]
  change (∑ A, ∑ B, f (S.fork.start (r A B)) (S.centerAt (r A B))
    (S.fork.finish (r A B)) * S.fork.weighed R Q (r A B)) = _
  simp_rw [he]
  simp_rw [sum_comm (s := (univ : Finset (Family Ω N))) (t := (univ : Finset (Labels L N)))]
  simp only [matrix,of_apply,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

theorem weighed_sum (R Q : Field L N) (f : Family Ω N → ℝ) :
    (∑ A, f A * S.weighed R Q A) =
      ∑ X, ∑ Y, S.measure N f X Y * R X * Q Y := by
  simp only [measure_apply,sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (Labels L N))) (t := (univ : Finset (Family Ω N)))]
  apply sum_congr rfl
  intro A _
  simp [fixed,ite_and,ite_mul,mul_ite,weighed,mul_assoc]

end Segment

end

section

theorem sum_boltz (g s t : ℝ) (Y : Labels L N) (X : Fock L N) :
    ∑ U, paths L N g t U Y * boltz g s X U = boltz g (s+t) X Y := by
  have h : (paths L N g t)ᵀ * (B L N * bare L N g s) = B L N * bare L N g (s+t) := by
    rw [paths_symm,← Matrix.mul_assoc,show paths L N g t * B L N = B L N * bare L N g t
      from paths_acts _ _ _ _,Matrix.mul_assoc,← bare_add,add_comm s]
  simpa only [Matrix.mul_apply,transpose_apply,boltz] using
    congrArg (fun A => A Y X) h

theorem boltz_fuse (g s t : ℝ) (X Y : Labels L N) :
    ∑ m, boltz g s m X * boltz g t m Y = closure (bare L N g (s+t)) Y X := by
  have h : B L N * bare L N g s * (B L N * bare L N g t)ᵀ = (closure (bare L N g (s+t)))ᵀ := by
    rw [transpose_mul,bare_symm,closure_symm (bare_symm _ _ _ _),closure,bare_add]
    simp only [Matrix.mul_assoc]
  change (B L N * bare L N g s * (B L N * bare L N g t)ᵀ) X Y = _
  rw [h,transpose_apply]

namespace Segment

variable {Ω : Type} [Fintype Ω] (S : Segment L Ω)

omit [Fintype Ω] in
theorem weighed_fuse (g s t : ℝ) (A : Family Ω N) :
    ∑ X, S.weighed (boltz g s X) (boltz g t X) A = S.massAt (bare L N g (s+t)) A := by
  simp only [weighed,mul_assoc,← mul_sum,boltz_fuse,massAt]

theorem weighed_closed (g s t : ℝ) (f : Family Ω N → ℝ) :
    (∑ X, ∑ A, f A * S.weighed (boltz g s X) (boltz g t X) A) =
      S.closed (bare L N g (s+t)) f := by
  rw [sum_comm]
  simp only [← mul_sum,weighed_fuse,closed]

end Segment

end

end BH

end

/-!
## A uniform joint shortage estimate from one thousand replacements
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {N : ℕ}

section

variable {Ω : Type}

def floorRate (B : ℝ) := B/(190*10^6)

def rateLog (n : ℕ) : ℝ := -(44/100) * n + n*((n:ℝ)-1001)/5000

theorem rateLog_zero : rateLog 0 = 0 := by simp [rateLog]

theorem rateLog_done : rateLog 1000 ≤ -440 := by norm_num [rateLog]

theorem resample_rate {B : ℝ} (hb : 38*10^10 ≤ B) {j : ℕ} (hj : j < 1000) :
    floorRate B+j+1 ≤
      (112/10^10 * (94/100 * B-j-(floorRate B+j+1))) *
        Real.exp (rateLog (j+1)-rateLog j) := by
  have hj' : (j:ℝ) < 1000 := by exact_mod_cast hj
  have hj₀ := Nat.cast_nonneg (α := ℝ) j
  have hc : 3990 * (B/(38*10^10)) ≤
      112/10^10 * (94/100 * B-j-(floorRate B+j+1)) := by
    unfold floorRate
    linarith only [hb,hj']
  have hr : 0 < B/(38*10^10) := by linarith only [hb]
  have hq : Real.exp (44/100) ≤ 156/100 := by
    apply le_trans (le_highExp 0 (by norm_num : (0:ℝ) ≤ 44/100)
      (by norm_num) (by norm_num))
    norm_num [highExp,lowExp]
  have he : 64/100 ≤ Real.exp (-(44/100)) := by
    rw [Real.exp_neg,← one_div]
    apply le_trans _ (one_div_le_one_div_of_le (Real.exp_pos _) hq)
    norm_num
  have hu : rateLog (j+1) - rateLog j = -(44/100)+((j:ℝ)-500)/2500 := by
    simp only [rateLog,Nat.cast_add,Nat.cast_one];ring
  rw [hu,Real.exp_add]
  apply le_trans _ (mul_le_mul hc (mul_le_mul he (Real.add_one_le_exp _)
    (by linarith only [hj₀]) (Real.exp_pos _).le)
    (by linarith only [hj₀]) ((show 0 ≤ 3990*(B/(38*10^10)) by positivity).trans hc))
  unfold floorRate
  linarith only [hb,mul_le_mul_of_nonneg_right hb hj₀]

theorem iterate_bound [Fintype Ω] {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a)
    {B : ℝ} (hb : 38*10^10 ≤ B) (E : ℕ → Ω → Prop)
    (he : ∀ j : ℕ, j < 1000 →
      112/10^10 * (94/100 * B-j-(floorRate B+j+1)) * chance p (E j) ≤
      (floorRate B+j+1)*chance p (E (j+1))) :
    chance p (E 0) ≤ Real.exp (-440) * chance p (E 1000) := by
  have hi (n : ℕ) (hn : n ≤ 1000) :
      chance p (E 0) ≤ Real.exp (rateLog n) * chance p (E n) := by
    induction n with
    | zero => rw [rateLog_zero,Real.exp_zero,one_mul]
    | succ n ih =>
      have h₁ := (he n hn).trans (mul_le_mul_of_nonneg_right
        (resample_rate hb hn) (chance_nn hp _))
      have hc : 0 < 112/10^10 * (94/100 * B-n-(floorRate B+n+1)) := by
        unfold floorRate
        linarith only [hb,show (n:ℝ) < 1000 by exact_mod_cast (show n < 1000 from hn)]
      rw [mul_assoc _ (Real.exp _)] at h₁
      apply (ih (by omega)).trans
      apply (mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ hc).mp h₁)
        (Real.exp_pos _).le).trans
      rw [← mul_assoc,← Real.exp_add,add_sub_cancel]
  exact (hi 1000 le_rfl).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr rateLog_done)
    (chance_nn hp _))

end

section

variable {Ω : Type}

variable [Fintype Ω] {ι : Type}

theorem chance_intersection (p : Ω → ℝ) (_hp : ∀ a, 0 ≤ p a) {u : ℝ}
    (I : Finset ι) (E : ι → Ω → Prop)
    (he : ∀ J ⊆ I, ∀ i ∈ I, i ∉ J →
      chance p (fun a => E i a ∧ ∀ j ∈ J, E j a) ≤
        Real.exp u * chance p (fun a => ∀ j ∈ J, E j a)) :
    chance p (fun a => ∀ i ∈ I, E i a) ≤ Real.exp (u*I.card) * ∑ a, p a := by
  have hi (K : Finset ι) (hk : K ⊆ I) :
      chance p (fun a => ∀ i ∈ K, E i a) ≤ Real.exp (u*K.card) * ∑ a, p a := by
    induction K using Finset.induction_on with
    | empty => simp [chance]
    | @insert i K h ih =>
      have hs := (insert_subset_iff.mp hk)
      rw [card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
        add_comm,Real.exp_add,mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih hs.2) (Real.exp_pos u).le)
      simpa only [forall_mem_insert] using he K hs.2 i hs.1 h
  exact hi I (Subset.refl _)

theorem pool_tail {X : Type} [Fintype X] {B : ℝ} (hb : 38*10^10 ≤ B)
    (p : Family Ω N → ℝ) (hp : ∀ a, 0 ≤ p a) (key : Ω → X) (I : Finset ι)
    (P : ι → Pool Ω) (d : ι → Ω → ℝ) (E : ι → ℕ → Family Ω N → Prop)
    (hd : ∀ i ∈ I, ∀ a, 0 ≤ d i a ∧ d i a ≤ 1)
    (he : ∀ i ∈ I, ∀ n : ℕ, n ≤ 1000 → ∀ a, E i n a → 94/100*B-n ≤ ∑ j, d i (a j))
    (hr : ∀ i ∈ I, ∀ n : ℕ, n ≤ 1000 → ∀ a, E i n a → ((P i).rank a:ℝ) ≤ floorRate B + n)
    (hf : ∀ i ∈ I, ∀ n : ℕ, n < 1000 → ∀ J ⊆ I, i ∉ J →
      (P i).Exchange key (d i) (112/10^10) p
        (fun a => E i n a ∧ ∀ j ∈ J, E j 0 a)
        (fun a => E i (n+1) a ∧ ∀ j ∈ J, E j 0 a)) :
    chance p (fun a => ∀ i ∈ I, E i 0 a) ≤ Real.exp (-440*I.card) * ∑ a, p a := by
  apply chance_intersection p hp I (fun i => E i 0)
  intro J hj i hi h
  let H := fun n a => E i n a ∧ ∀ j ∈ J, E j 0 a
  apply le_trans (b := Real.exp (-440) * chance p (H 1000)) _
    (mul_le_mul_of_nonneg_left (chance_mono hp (fun a ha => ha.2)) (Real.exp_pos _).le)
  refine iterate_bound hp hb H (fun n hn => ?_)
  exact (hf i hi n hn J hj h).bound hp (fun a => (hd i hi a).1) (fun a => (hd i hi a).2)
    (by norm_num) (fun a ha => he i hi n hn.le a ha.1)
    (fun a ha => by linarith only [hr i hi n hn.le a ha.1])
    (fun a ha => by simpa [add_assoc] using hr i hi (n+1) hn a ha.1)

end

end BH

end

/-!
## Exact disintegration at fixed anchors
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {Ω : Type}

def marginalCost (c : Ω → Ω → ℝ) (A : Family Ω N) (i : Fin N) (b : Ω) :=
  ∑ j ∈ univ.erase i, c b (A j)

theorem split_charge {c : Ω → Ω → ℝ} (hc : ∀ a b, c a b = c b a)
    (A : Family Ω N) (i : Fin N) (b : Ω) :
    pairSum c (Function.update A i b) =
      (∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, if j = k then 0 else c (A j) (A k))/2 +
        marginalCost c A i b := by
  let T := Function.update A i b
  let f := fun j k => if j = k then (0:ℝ) else c (T j) (T k)
  have he (j : Fin N) (hj : j ∈ univ.erase i) : T j = A j :=
    Function.update_of_ne (mem_erase.mp hj).1 _ _
  have hr : ∑ k, f i k = marginalCost c A i b := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [f,ite_true,zero_add,marginalCost]
    refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (mem_erase.mp hk).1.symm,he k hk]
    simp [T]
  have ht (j) (hj : j ∈ univ.erase i) :
      ∑ k, f j k = c b (A j) + ∑ k ∈ univ.erase i, if j = k then 0 else c (A j) (A k) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [f,he j hj,ite_eq_right (mem_erase.mp hj).1]
    congr 1
    · rw [hc];simp [T]
    exact sum_congr rfl fun k hk => by rw [he k hk]
  change (∑ j, ∑ k, f j k)/2 = _
  rw [← add_sum_erase _ _ (mem_univ i),hr,sum_congr rfl ht,sum_add_distrib]
  unfold marginalCost
  ring

namespace Segment

variable (S : Segment L Ω) (A : Family Ω N) (i : Fin N)

def remnant (M : Op L N) (x z : Site L) :=
  (∏ j ∈ univ.erase i, S.w (A j)) *
    Real.exp (-((∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i,
      if j = k then 0 else S.cost (A j) (A k))/2)) *
    closure M (Function.update (S.finish A) i z) (Function.update (S.start A) i x)

theorem remnant_nn {M : Op L N} (hM : ∀ x y, 0 ≤ closure M x y) (x z : Site L) :
    0 ≤ S.remnant A i M x z :=
  mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => S.nonneg _) (Real.exp_pos _).le) (hM _ _)

theorem mass_split (hc : ∀ a b, S.cost a b = S.cost b a) (M : Op L N) (b : Ω) :
    S.massAt M (Function.update A i b) =
    S.remnant A i M (S.src b) (S.dst b) *
      (S.w b * Real.exp (-marginalCost S.cost A i b)) := by
  have h (f : Ω → Site L) : f ∘ Function.update A i b =
      Function.update (f ∘ A) i (f b) := by
    funext k
    by_cases he : k = i <;> simp [he]
  rw [massAt,value,split_charge hc,neg_add,Real.exp_add,← mul_prod_erase _ _ (mem_univ i)]
  have hf := prod_congr (s₁ := univ.erase i) (s₂ := univ.erase i) rfl
    (fun j hj => congrArg S.w (Function.update_of_ne (mem_erase.mp hj).1 b A))
  rw [hf,Function.update_self]
  simp only [remnant,finish,start,h]
  ring

end Segment

end

section

namespace Segment

variable {Ω : Type} (S : Segment L Ω)

def anchors (b : Ω) := (S.src b,S.dst b)

theorem mass_split_key (hc : ∀ a b, S.cost a b = S.cost b a) (M : Op L N)
    (A : Family Ω N) (i : Fin N) (b : Ω) (x z : Site L) (f : Ω → ℝ) :
    (if (x,z) = S.anchors b then f b * S.massAt M (Function.update A i b) else 0) =
      S.remnant A i M x z * (S.trialPath f x z b * Real.exp (-marginalCost S.cost A i b)) := by
  simp only [anchors,Prod.mk.injEq,trialPath]
  split
  · next he => rw [mass_split _ _ _ hc,he.1,he.2];ring
  simp

theorem charge_nonneg (A : Family Ω N) (i : Fin N) (b : Ω) :
    0 ≤ marginalCost S.cost A i b := sum_nonneg fun _ _ => S.repels _ _

theorem exchange_build [Fintype Ω] {M : Op L N} (hM : ∀ x y, 0 ≤ closure M x y)
    (hc : ∀ a b, S.cost a b = S.cost b a)
    {P : Pool Ω} {d : Ω → ℝ} {η : ℝ} (hd : ∀ b, 0 ≤ d b) (hη : 0 ≤ η)
    {E F : Family Ω N → Prop}
    (he : ∀ A, E A → ∀ i, i ∉ P.pick A → 0 < d (A i) →
      η * S.single d (S.src (A i)) (S.dst (A i)) ≤
        ∑ b, S.trialPath (fun b => if P.CanAdd A b ∧ F (Function.update A i b)
          then 1 else 0) (S.src (A i)) (S.dst (A i)) b *
          Real.exp (-marginalCost S.cost A i b)) :
    P.Exchange S.anchors d η (S.massAt M) E F := by
  intro A ha i hi hd'
  let x := S.src (A i)
  let z := S.dst (A i)
  let f := fun b => if P.CanAdd A b ∧ F (Function.update A i b) then (1:ℝ) else 0
  have h₁ := mul_le_mul_of_nonneg_left (he A ha i hi hd') (S.remnant_nn A i hM x z)
  rw [← mul_assoc,mul_comm _ η,mul_assoc,Finset.mul_sum (a := S.remnant A i M x z)] at h₁
  refine le_trans ?_ (h₁.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ hη
    rw [single,of_apply,Finset.mul_sum]
    refine sum_le_sum fun b _ => ?_
    have h₀ := S.mass_split_key hc M A i b x z d
    convert le_trans h₀.le _ using 1
    · congr 1
    apply mul_le_mul_of_nonneg_left _ (S.remnant_nn _ _ hM _ _)
    apply mul_le_of_le_one_right _ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (S.charge_nonneg _ _ _)))
    unfold trialPath
    split
    · exact mul_nonneg (hd _) (S.nonneg _)
    exact le_rfl
  refine sum_le_sum fun b _ => ?_
  rw [← S.mass_split_key hc M A i b x z f]
  simp only [f,ite_mul,one_mul,zero_mul,ite_and,anchors,x,z,Prod.mk.injEq]
  split_ifs <;> simp_all only [le_refl]

end Segment

end

end BH

end

/-!
## A uniform-in-location disintegration on cells and pairs
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L : ℕ}

section

variable {n : ℕ} {h g : ℝ}

namespace Plot

variable (T : Plot L h) (F : Frame L n h g)

def share (u v y : Site L) := T.seed u v / (F.inner.base u y * F.inner.base v y)

def tint (a b : Film L n) : ℝ :=
  let x := F.inner.seg.dst a
  if x ∈ T.area ∧ x = F.inner.seg.dst b then
    T.share F (F.inner.seg.src a) (F.inner.seg.src b) x *
    fenced (Zone x F.inner.r) a * fenced (Zone x F.inner.r) b
  else 0

theorem share_nn (u v y : Site L) : 0 ≤ T.share F u v y :=
  div_nonneg (T.seed_nn _ _) (mul_nonneg (F.inner.base_nn _ _) (F.inner.base_nn _ _))

theorem share_le {y : Site L} (hy : y ∈ T.area) (u v : Site L) :
    T.share F u v y ≤ 1/7 := by
  rcases (T.seed_nn u v).eq_or_lt with hz|hz
  · simp [share,← hz]
  have h₀ := T.seed_eligible hz
  have h₁ := F.inner.base_pos (F.inner_fit h₀.1 (T.inside y hy)).1
  have h₂ := F.inner.base_pos (F.inner_fit h₀.2 (T.inside y hy)).1
  exact (div_le_iff₀ (mul_pos h₁ h₂)).mpr (T.seed_le F hy _ _)

theorem tint_le (a b : Film L n) :
    0 ≤ T.tint F a b ∧ T.tint F a b ≤ if F.inner.seg.dst a ∈ T.area then 1/7 else 0 := by
  let y := F.inner.seg.dst a
  have h₁ := T.share_nn F (F.inner.seg.src a) (F.inner.seg.src b) y
  unfold tint
  change 0 ≤ (if y ∈ T.area ∧ y = _ then _ else _) ∧ _
  dsimp only
  split_ifs with h₀ h₂
  · have h₂ := T.share_le F h₀.1 (F.inner.seg.src a) (F.inner.seg.src b)
    rcases fenced_iff (Zone y F.inner.r) a with ha|ha <;>
      rcases fenced_iff (Zone y F.inner.r) b with hb|hb <;>
      simp only [← show F.inner.seg.dst a = y from rfl] at ha hb <;>
      simp [ha,hb]
    simpa [y] using And.intro h₁ h₂
  · exact False.elim (h₂ h₀.1)
  all_goals norm_num

theorem tint_identity (a b : Film L n) :
    F.inner.seg.fork.w (a,b) * T.tint F a b =
      ∑ y ∈ T.area, T.seed (F.inner.seg.src a) (F.inner.seg.src b) *
        F.inner.fly (F.inner.seg.src a) y a * F.inner.fly (F.inner.seg.src b) y b := by
  let s := F.inner.seg
  let y := s.dst a
  have h (x : Site L) (he : x ≠ y) : F.inner.fly (s.src a) x a = 0 := by
    rw [Arc.fly,Arc.openPath,Segment.trialPath,ite_eq_right (fun h => he h.2),zero_div]
  by_cases hy : y ∈ T.area
  · rw [sum_eq_single_of_mem y hy (fun x _ he => by rw [h x he,mul_zero,zero_mul])]
    simp only [y,s,Segment.fork_weight,tint,share,Arc.fly,Arc.openPath,Segment.trialPath,
      show F.inner.seg.dst a ∈ T.area from hy,true_and,ite_true]
    split_ifs <;> first | simp | ring
  have he : F.inner.seg.dst a ∉ T.area := hy
  simp only [tint,he,false_and,ite_false,mul_zero]
  exact (sum_eq_zero (fun x hx => by rw [h x (ne_of_mem_of_not_mem hx hy),mul_zero,zero_mul])).symm

end Plot

end

section

variable {n : ℕ} {h g : ℝ}

structure Board (L : ℕ) (h : ℝ) (ι : Type) [Fintype ι] where
  target : ι → Plot L h
  spread : ∀ y, (univ.filter (fun i => y ∈ (target i).area)).card ≤ 7

abbrev Route (L n : ℕ) := (Film L n × Film L n) × (Film L n × Film L n)

abbrev Ticket (L n : ℕ) (ι : Type) := Route L n × Option ι

namespace Frame

variable (F : Frame L n h g)

def side := F.wing.seg.link F.inner.seg

def scene := F.side.fork

theorem side_walk : F.side.single (fun _ => 1) = walk L (largeTick h) := by
  have he := F.wing.seg.link_single F.inner.seg (fun _ => 1) (fun _ => 1)
  have ht : largeTick h = wingTick h + innerTick h := by
    unfold largeTick wingTick innerTick;ring
  simp only [one_mul,F.wing.single,F.inner.single,← walk_add] at he
  rw [ht];exact he

theorem scene_cost (a b : Route L n) :
    F.scene.cost a b = F.scene.cost b a := by
  change (F.wing.seg.cost _ _ + F.inner.seg.cost _ _) +
    (F.wing.seg.cost _ _ + F.inner.seg.cost _ _) = _
  rw [F.wing.cost_symm,F.inner.cost_symm,F.wing.cost_symm a.2.1,F.inner.cost_symm a.2.2]
  rfl

end Frame

namespace Board

variable {ι : Type} [Fintype ι] (D : Board L h ι) (F : Frame L n h g)

def color : Dye (Route L n) ι where
  tint a i := (D.target i).tint F a.1.2 a.2.2
  nn a i := ((D.target i).tint_le F a.1.2 a.2.2).1
  cap a := by
    apply (sum_le_sum (s := univ) fun i _ => ((D.target i).tint_le F a.1.2 a.2.2).2).trans
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have h₀ : ((univ.filter fun i => F.inner.seg.dst a.1.2 ∈ (D.target i).area).card:ℝ) ≤ 7 :=
      by exact_mod_cast D.spread (F.inner.seg.dst a.1.2)
    linarith only [h₀]

def layer := F.scene.dye (D.color F)

theorem layer_cost (a b : Ticket L n ι) :
    (D.layer F).cost a b = (D.layer F).cost b a := F.scene_cost a.1 b.1

theorem layer_total (x z : Site L) (f : Triple L) :
    (D.layer F).single (fun a => F.side.via F.side.reverse f a.1) x z =
      viaKernel (largeTick h) f x z := by
  rw [← F.side.via_single F.side.reverse F.side_walk (F.side.reverse_walk F.side_walk)]
  simp only [Segment.single,of_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  let w : Route L n := ((a,b),(c,d))
  change (∑ i : Option ι, if x = F.scene.src w ∧ z = F.scene.dst w then
    F.side.via F.side.reverse f w * (F.scene.w w * (D.color F).law w i) else 0) =
    F.scene.trialPath (F.side.via F.side.reverse f) x z w
  unfold Segment.trialPath
  split_ifs <;> simp only [← mul_sum,Dye.law_one,mul_one,sum_const_zero]

end Board

end

end BH

end

/-!
## Two-time law on the inner pair of marked bridges
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

abbrev Report (L n : ℕ) (ι : Type) := (Film L n × Film L n) × Option ι

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def paint : Dye (Film L n × Film L n) ι where
  tint a i := (D.target i).tint F a.1 a.2
  nn a i := ((D.target i).tint_le F a.1 a.2).1
  cap a := (D.color F).cap ((a.1,a.1),(a.2,a.2))

def core := F.inner.seg.fork.dye (D.paint F)

def assemble (β x : ℝ) (m : Fock L N) :=
  (D.core F).weighed (boltz g (x-innerTick h) m) (boltz g (β-x-innerTick h) m)

def archive (β : ℝ) (A : Family (Report L n ι) N) :=
  (D.core F).massAt (bare L N g (β-(innerTick h+innerTick h))) A

theorem assemble_nonneg {β x : ℝ} (hx : 2*h^2 ≤ x) (hb : 2*h^2 ≤ β-x)
    (m : Fock L N) (A : Family (Report L n ι) N) : 0 ≤ D.assemble F β x m A := by
  have hp := pow_pos F.pos 2
  apply Segment.weighed_nn
  · exact fun _ => (boltz_pos _ (by unfold innerTick;linarith) _ _).le
  exact fun _ => (boltz_pos _ (by unfold innerTick;linarith) _ _).le

theorem archive_eq (β x : ℝ) (A : Family (Report L n ι) N) :
    ∑ m, D.assemble F β x m A = D.archive F β A := by
  rw [archive,show β-(innerTick h+innerTick h) = x-innerTick h+(β-x-innerTick h) by ring]
  exact Segment.weighed_fuse _ _ _ _ _

end Board

namespace Frame

variable (F : Frame L n h g)

def spot (a : Report L n ι) := F.inner.seg.dst a.1.1

def inspect (A : Family (Report L n ι) N) := F.spot ∘ A

def readout (a : Report L n ι) := (F.inner.seg.src a.1.1,F.inner.seg.src a.1.2)

end Frame

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

abbrev Records (L N : ℕ) := Labels L N → Labels L N → Labels L N → ℝ

def tripleSum (A : Raw L N) (R Q : Field L N) (f : Records L N) :=
  ∑ Y, ∑ X, ∑ W, f X Y W * (A X Y * R X) * (A W Y * Q W)

namespace Board

variable (D : Board L h ι) (F : Frame L n h g)

def observe (f : Records L N) (A : Family (Report L n ι) N) :=
  f ((D.core F).start A) (F.inspect A) ((D.core F).finish A)

theorem assemble_sum (β x : ℝ) (m : Fock L N) (f : Records L N) :
    (∑ A, D.observe F f A * D.assemble F β x m A) =
      tripleSum (F.inner.seg.matrix N) (boltz g (x-innerTick h) m)
        (boltz g (β-x-innerTick h) m) f := by
  let S := F.inner.seg
  exact ((S.fork.dye_weighed (D.paint F) _ _
    (fun A => f (S.fork.start A) (S.centerAt A) (S.fork.finish A))).trans
    (S.fork_sum _ _ f))

end Board

theorem MatLimit.triples {A : ℕ → Raw L N} {B : Raw L N} (ht : MatLimit A B)
    (R Q : Field L N) (f : Records L N) :
    Tendsto (fun n => tripleSum (A n) R Q f) atTop (𝓝 (tripleSum B R Q f)) :=
  tendsto_finsetSum _ fun Y _ => tendsto_finsetSum _ fun X _ => tendsto_finsetSum _ fun W _ =>
    (tendsto_const_nhds.mul ((ht X Y).mul_const _)).mul ((ht W Y).mul_const _)

theorem triple_center (g β x t : ℝ) (m : Fock L N) (f : Field L N) :
    tripleSum (paths L N g t) (boltz g (x-t) m) (boltz g (β-x-t) m) (fun _ Y _ => f Y) =
    ∑ Y, f Y * joint g β x m Y := by
  simp only [tripleSum,← mul_sum,sum_boltz,sub_add_cancel,← sum_mul,joint]
  exact sum_congr rfl fun _ _ => by ring

end

section

theorem sum_boltz' (g s t : ℝ) (Y : Labels L N) (X : Fock L N) :
    ∑ U, paths L N g t Y U * boltz g s X U = boltz g (s+t) X Y := by
  conv_lhs => rw [← paths_symm]
  exact sum_boltz _ _ _ _ _

theorem triple_first (g β x t : ℝ) (m : Fock L N) (f : Field L N) :
    tripleSum (paths L N g t) (boltz g (x-t) m) (boltz g (β-x-t) m) (fun U _ _ => f U) =
    ∑ Y, f Y * joint g β (x-t) m Y := by
  unfold tripleSum
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  simp only [← mul_sum,sum_boltz,sub_add_cancel]
  simp only [mul_assoc (f Y),← mul_sum]
  rw [show (∑ i, paths L N g t Y i * boltz g (x-t) m Y * boltz g (β-x) m i) =
    boltz g (x-t) m Y * boltz g (β-x+t) m Y by
      rw [← sum_boltz',mul_sum]; exact sum_congr rfl fun i _ => by ring,joint,sub_sub_eq_add_sub]
  rw [show β+t-x=β-x+t by ring,mul_comm (boltz g (x-t) m Y)]

theorem triple_last (g β x t : ℝ) (m : Fock L N) (f : Field L N) :
    tripleSum (paths L N g t) (boltz g (x-t) m) (boltz g (β-x-t) m) (fun _ _ U => f U) =
    ∑ Y, f Y * joint g β (β-x-t) m Y := by
  rw [← triple_first g β (β-x) t,sub_sub_cancel]
  unfold tripleSum
  refine sum_congr rfl fun Y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def pathLog (g β x t : ℝ) (m : Fock L N) : Records L N :=
  fun U Y W => Real.log (boltz g (x-t) m U) + Real.log (boltz g (β-x-t) m W) -
    Real.log (boltz g x m Y) - Real.log (boltz g (β-x) m Y)

theorem triple_logs (L N : ℕ) (g β x t : ℝ) :
    (∑ m : Fock L N, tripleSum (paths L N g t) (boltz g (x-t) m)
      (boltz g (β-x-t) m) (pathLog g β x t m)) =
    recordLog L N g β (x-t) + recordLog L N g β (β-x-t) -
      recordLog L N g β x - recordLog L N g β (β-x) := by
  simp only [recordLog,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  have hx (u : ℝ) : ∑ Y, joint g β u m Y * Real.log (boltz g u m Y) =
      ∑ Y, Real.log (boltz g u m Y) * joint g β u m Y :=
    sum_congr rfl fun Y _ => mul_comm _ _
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,hx,hx,hx,hx,
    ← triple_first g β x t,← triple_last g β x t,← triple_center g β x t]
  have hs (Y) : joint g β (β-x) m Y = joint g β x m Y := by
    rw [joint,sub_sub_cancel,joint,mul_comm]
  simp_rw [hs]
  rw [← triple_center g β x t]
  simp only [tripleSum,pathLog,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]

end

section

variable {n : ℕ} {h g : ℝ}

variable {ι : Type} [Fintype ι]

variable {β x : ℝ} (D : Board L h ι)

def Board.snapshot (F : Frame L n h g) (β x : ℝ) (m : Fock L N) (Y : Labels L N) :=
  ∑ A, if F.inspect A = Y then D.assemble F β x m A else 0

theorem Board.snapshot_sum (F : Frame L n h g) (β x : ℝ) (m : Fock L N) (Y : Labels L N) :
    D.snapshot F β x m Y = tripleSum (F.inner.seg.matrix N) (boltz g (x-innerTick h) m)
      (boltz g (β-x-innerTick h) m) (fun _ W _ => if W = Y then 1 else 0) := by
  rw [← D.assemble_sum]
  simp only [Board.observe,Board.snapshot,ite_mul,one_mul,zero_mul]

theorem Board.snapshot_limit (N : ℕ) (hg : 0 ≤ g) (hh : 5000 ≤ h)
    (hx : 2*h^2 ≤ x) (hb : 2*h^2 ≤ β-x) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ F : Frame L n h g, ∀ m : Fock L N, ∀ Y,
      (1-a)*joint g β x m Y ≤ D.snapshot F β x m Y ∧
      D.snapshot F β x m Y ≤ (1+a)*joint g β x m Y := by
  have ht : 0 < innerTick h := by linarith only [(tick_sizes hh).1]
  have hp : 0 < h^2 := pow_pos (by linarith : 0 < h) 2
  have hr := film_limit L hg ht N
  simp_rw [forall_comm (α := Frame L _ h g) (β := Fock L N)]
  apply eventually_all.mpr
  intro m
  simp_rw [forall_comm (α := Frame L _ h g) (β := Labels L N)]
  apply eventually_all.mpr
  intro Y
  have h₀ : 0 < joint g β x m Y :=
    mul_pos (boltz_pos _ (by linarith) _ _) (boltz_pos _ (by linarith) _ _)
  have he := hr.triples (boltz g (x-innerTick h) m) (boltz g (β-x-innerTick h) m)
    (fun _ W _ => if W = Y then 1 else 0)
  simp only [triple_center,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at he
  filter_upwards [he.eventually (eventually_ge_nhds
      (show (1-a)*joint g β x m Y < joint g β x m Y by nlinarith)),
    he.eventually (eventually_le_nhds (show joint g β x m Y < (1+a)*joint g β x m Y by
      nlinarith))] with n hl hu F
  rw [D.snapshot_sum]
  exact ⟨hl,hu⟩

end

end BH

end

/-!
## The free four-arc proposal and its repulsive cost
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section

variable {n : ℕ} {h g : ℝ}

namespace Frame

variable (F : Frame L n h g)

def roll (x z u v y : Site L) (a : Route L n) :=
  (F.wing.fly x u a.1.1 * F.inner.fly u y a.1.2) *
  (F.wing.fly z v a.2.1 * F.inner.fly v y a.2.2)

theorem roll_nn (x z u v y : Site L) (a : Route L n) :
    0 ≤ F.roll x z u v y a :=
  mul_nonneg (mul_nonneg (F.wing.fly_nn _ _ _) (F.inner.fly_nn _ _ _))
    (mul_nonneg (F.wing.fly_nn _ _ _) (F.inner.fly_nn _ _ _))

def Matches (x z u v y : Site L) (a : Route L n) :=
  0 < F.wing.fly x u a.1.1 ∧ 0 < F.inner.fly u y a.1.2 ∧
  0 < F.wing.fly z v a.2.1 ∧ 0 < F.inner.fly v y a.2.2

theorem roll_pos {x z u v y : Site L} {a : Route L n} (ha : 0 < F.roll x z u v y a) :
    F.Matches x z u v y a := by
  have h₁ := pos_of_mul_pos_left ha (mul_nonneg (F.wing.fly_nn _ _ _) (F.inner.fly_nn _ _ _))
  have h₂ := pos_of_mul_pos_right ha (mul_nonneg (F.wing.fly_nn _ _ _) (F.inner.fly_nn _ _ _))
  exact ⟨pos_of_mul_pos_left h₁ (F.inner.fly_nn _ _ _),
    pos_of_mul_pos_right h₁ (F.wing.fly_nn _ _ _),
    pos_of_mul_pos_left h₂ (F.inner.fly_nn _ _ _),
    pos_of_mul_pos_right h₂ (F.wing.fly_nn _ _ _)⟩

def Fit (x z u v y : Site L) :=
  F.wing.Fit x u ∧ F.inner.Fit u y ∧ F.wing.Fit z v ∧ F.inner.Fit v y

theorem roll_sum {x z u v y : Site L} (hf : F.Fit x z u v y) :
    ∑ a, F.roll x z u v y a = 1 := by
  simp only [roll,Fintype.sum_prod_type,← Finset.mul_sum,
    F.wing.fly_total hf.1.1,F.inner.fly_total hf.2.1.1,F.wing.fly_total hf.2.2.1.1,
    F.inner.fly_total hf.2.2.2.1,mul_one]

def burden (x z u v y : Site L) (b : Route L n) :=
  (F.wing.against x u b.1.1 + F.inner.against u y b.1.2) +
  (F.wing.against z v b.2.1 + F.inner.against v y b.2.2)

theorem roll_fee {x z u v y : Site L} (hf : F.Fit x z u v y) (b : Route L n) :
    ∑ a, F.roll x z u v y a * F.scene.cost a b = F.burden x z u v y b := by
  have he (a : Route L n) : F.scene.cost a b =
      (F.wing.seg.cost a.1.1 b.1.1 + F.inner.seg.cost a.1.2 b.1.2) +
      (F.wing.seg.cost a.2.1 b.2.1 + F.inner.seg.cost a.2.2 b.2.2) := rfl
  simp only [he,roll,Fintype.sum_prod_type,mul_add,sum_add_distrib]
  simp only [← Finset.sum_mul,← Finset.mul_sum,
    F.inner.fly_total hf.2.1.1,F.wing.fly_total hf.2.2.1.1,F.inner.fly_total hf.2.2.2.1,mul_one]
  simp only [mul_assoc,← Finset.sum_mul,← Finset.mul_sum,F.wing.fly_total hf.1.1,
    F.inner.fly_total hf.2.1.1,F.wing.fly_total hf.2.2.1.1,one_mul]
  rfl

end Frame

end

section

variable {n : ℕ} {h g : ℝ}

namespace Board

variable {ι : Type} [Fintype ι] (D : Board L h ι) (F : Frame L n h g)

theorem roll_exp {x z u v y : Site L} (hf : F.Fit x z u v y) (A : Family (Ticket L n ι) N)
    (i : Fin N) (k : ι) (hc : (∑ j, F.burden x z u v y (A j).1) ≤ 37/10) :
    24/1000 ≤ ∑ a, F.roll x z u v y a *
      Real.exp (-marginalCost (D.layer F).cost A i (a,some k)) := by
  have he : 24/1000 ≤ Real.exp (-(37/10)) := by
    rw [Real.exp_neg,← one_div]
    apply le_trans _ (one_div_le_one_div_of_le (Real.exp_pos _)
      (le_highExp 3 (by norm_num : (0:ℝ) ≤ 7/10) (by norm_num) (by norm_num)))
    norm_num [highExp,lowExp]
  apply he.trans
  apply le_trans _ (weighted_exp_lower (F.roll _ _ _ _ _)
    (fun a => -marginalCost (D.layer F).cost A i (a,some k))
    (F.roll_nn _ _ _ _ _) (-(37/10)) ?_)
  · rw [F.roll_sum hf,mul_one]
  simp only [F.roll_sum hf,mul_one,mul_neg,sum_neg_distrib,neg_le_neg_iff,marginalCost,
    Finset.mul_sum]
  rw [sum_comm]
  apply le_trans _ hc
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) (fun j _ _ => ?_))
  · refine sum_le_sum fun j _ => ?_
    exact (F.roll_fee hf (A j).1).le
  rw [← F.roll_fee hf]
  exact sum_nonneg fun a _ => mul_nonneg (F.roll_nn _ _ _ _ _ a) (F.scene.repels a (A j).1)

theorem wing_part {x u : Site L} (hf : F.wing.Fit x u) (a : Film L n) :
    F.wing.base x u * F.wing.fly x u a ≤ F.wing.seg.w a := by
  rw [Arc.fly,mul_div_cancel₀ _ (F.wing.base_pos hf.1).ne']
  exact F.wing.path_le _ _ _

theorem strand_part {a : Film L n} {u y : Site L}
    (ha : 0 < F.inner.fly u y a) : F.inner.seg.src a = u ∧ F.inner.seg.dst a = y :=
  ⟨(F.inner.fly_stays ha).1,(F.inner.fly_stays ha).2.1⟩

end Board

end

end BH

end

/-!
## A lower comparison for the labelled trajectory proposal
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L : ℕ}

section

variable {n : ℕ} {h g : ℝ}

def wingTrial (h : ℝ) (x u : Site L) :=
  (237/1000/h)^3 * bell (2/11) (point h x-point h u)

def shot (h : ℝ) (x z u v : Site L) :=
  wingTrial h x u * wingTrial h z v * pinLaw h u v

def offerMass (h : ℝ) (x z : Site L) := ∑ u, ∑ v, shot h x z u v

theorem shot_nn {x z u v : Site L} (hp : 0 < h) : 0 ≤ shot h x z u v :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (bell_pos _ _).le)
    (mul_nonneg (by positivity) (bell_pos _ _).le)) (pinLaw_nn _ _)

theorem shot_pins {x z u v : Site L} (hp : 0 < shot h x z u v) :
    PinIn h u ∧ PinIn h v := by
  by_contra he
  simp [shot,pinLaw,he] at hp

theorem offer_fold (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    {x z : Site L} (hx : Inside 12 (point h x)) (hz : Inside 12 (point h z)) :
    ((237/1000)/h)^6 * ((1076/1000 * (1095/1000))^3 * pinFactor (point h x) (point h z)) ≤
      offerMass h x z := by
  have hp : 0 < h := by linarith only [hh]
  apply le_trans (mul_le_mul_of_nonneg_left (pinLaw_fold hh hl hx hz) (by positivity))
  simp only [Finset.mul_sum,offerMass]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  exact le_of_eq (by unfold shot wingTrial;ring)

theorem offer_floor (hh : 5000 ≤ h) (hl : 512*h ≤ L+3) (x z : Site L) :
    196/100000/h^3 * (broadBody h x z * (1-failure h x z)) ≤ offerMass h x z := by
  have hp : 0 < h := by linarith only [hh]
  by_cases he : Inside 12 (point h x) ∧ Inside 12 (point h z)
  · apply le_trans _ (offer_fold hh hl he.1 he.2)
    apply le_trans (mul_le_mul_of_nonneg_left (old_factor hh hl he.1 he.2) (by positivity))
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pinFactor_pos _ _).le
    field_simp
    norm_num
  rw [failure,ite_eq_right he,sub_self,mul_zero,mul_zero]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => shot_nn hp

namespace Plot

variable (T : Plot L h)

def anchorsOk (x z : Site L) :=
  Inside 12 (point h (x-T.center)) ∧ Inside 12 (point h (z-T.center))

def weight (x z u v : Site L) := T.rate * shot h (x-T.center) (z-T.center) (u-T.center) (v-T.center)

theorem weight_nn (hp : 0 < h) (x z u v : Site L) : 0 ≤ T.weight x z u v :=
  mul_nonneg T.rate_nn (shot_nn hp)

theorem weight_pins {x z u v : Site L} (hw : 0 < T.weight x z u v) : T.eligible u v :=
  shot_pins (pos_of_mul_pos_right hw T.rate_nn)

theorem fits (F : Frame L n h g) {x z u v y : Site L}
    (he : T.anchorsOk x z) (hp : T.eligible u v) (hy : y ∈ T.area) :
    F.Fit x z u v y :=
  ⟨F.wing_fit he.1 hp.1,F.inner_fit hp.1 (T.inside _ hy),
   F.wing_fit he.2 hp.2,F.inner_fit hp.2 (T.inside _ hy)⟩

end Plot

end

section

variable {n : ℕ} {h g : ℝ}

theorem Frame.wing_trial (F : Frame L n h g) {x u c : Site L}
    (hx : Inside 12 (point h (x-c))) (hu : PinIn h (u-c)) (a : Film L n) :
    wingTrial h (x-c) (u-c) * F.wing.fly x u a ≤ F.wing.seg.w a := by
  have ht : 0 < wingTick h := F.wing.pos
  have he := wing_lower F.size F.room hx hu
  rw [walk_relocate ht.le] at he
  exact (mul_le_mul_of_nonneg_right (he.trans (F.wing.base_lower (F.wing_fit hx hu).1))
    (F.wing.fly_nn _ _ a)).trans (Board.wing_part F (F.wing_fit hx hu) a)

theorem Plot.tint_lower (T : Plot L h) (F : Frame L n h g)
    {a b : Film L n} {u v y : Site L} (hy : y ∈ T.area)
    (ha : 0 < F.inner.fly u y a) (hb : 0 < F.inner.fly v y b) :
    T.seed u v * F.inner.fly u y a * F.inner.fly v y b ≤
      F.inner.seg.fork.w (a,b) * T.tint F a b := by
  rw [T.tint_identity,(F.inner.fly_stays ha).1,(F.inner.fly_stays hb).1]
  exact single_le_sum (f := fun z => T.seed u v * F.inner.fly u z a * F.inner.fly v z b) (fun _ _ => mul_nonneg (mul_nonneg (T.seed_nn _ _)
    (F.inner.fly_nn _ _ _)) (F.inner.fly_nn _ _ _)) hy

namespace Board

variable {ι : Type} [Fintype ι] (D : Board L h ι) (F : Frame L n h g)

theorem layer_expand (k : ι) {x z u v y : Site L} {a : Route L n}
    (he : F.Matches x z u v y a) :
    (D.layer F).w (a,some k) =
      F.wing.seg.w a.1.1 * F.wing.seg.w a.2.1 *
        (F.inner.seg.fork.w (a.1.2,a.2.2) * (D.target k).tint F a.1.2 a.2.2) := by
  have h₁ := (F.wing.fly_stays he.1).2.1.trans (F.inner.fly_stays he.2.1).1.symm
  have h₂ := (F.wing.fly_stays he.2.2.1).2.1.trans (F.inner.fly_stays he.2.2.2).1.symm
  have h₃ := (F.inner.fly_stays he.2.1).2.1.trans (F.inner.fly_stays he.2.2.2).2.1.symm
  change (if F.inner.seg.dst a.1.2 = F.inner.seg.dst a.2.2 then
    (if F.wing.seg.dst a.1.1 = F.inner.seg.src a.1.2 then F.wing.seg.w a.1.1 *
      F.inner.seg.w a.1.2 else 0) *
    (if F.wing.seg.dst a.2.1 = F.inner.seg.src a.2.2 then F.wing.seg.w a.2.1 *
      F.inner.seg.w a.2.2 else 0) else 0) * (D.target k).tint F a.1.2 a.2.2 = _
  simp only [Segment.fork_weight,ite_eq_left h₁,ite_eq_left h₂,ite_eq_left h₃]
  ring

theorem roll_lower (k : ι) {x z u v y : Site L} {a : Route L n}
    (hx : (D.target k).anchorsOk x z)
    (hp : (D.target k).eligible u v) (hy : y ∈ (D.target k).area)
    (he : F.Matches x z u v y a) :
    (D.target k).weight x z u v * F.roll x z u v y a ≤
      (D.layer F).w (a,some k) := by
  rw [D.layer_expand F k he]
  have hl := (D.target k).tint_lower F hy he.2.1 he.2.2.2
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (mul_nonneg (F.wing.seg.nonneg _)
    (F.wing.seg.nonneg _)))
  have ht := mul_le_mul (F.wing_trial hx.1 hp.1 a.1.1) (F.wing_trial hx.2 hp.2 a.2.1)
    (mul_nonneg (mul_nonneg (by have := F.pos;positivity) (bell_pos _ _).le)
      (F.wing.fly_nn _ _ _)) (F.wing.seg.nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (mul_nonneg (mul_nonneg
    ((D.target k).seed_nn _ _) (F.inner.fly_nn _ _ _)) (F.inner.fly_nn _ _ _)))
  unfold Plot.seed Plot.weight shot Frame.roll wingTrial
  exact le_of_eq (by ring)

end Board

end

end BH

end

/-!
## Marginal envelope for either inner pin under proposal sampling
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L : ℕ}

section

variable {n : ℕ} {h g : ℝ}

theorem jointScore_swap (u v : Vec3) : jointScore u v = jointScore v u := by
  simp only [jointScore,bell,← Real.exp_add,sizeSq,Finset.mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem shot_swap (x z u v : Site L) :
    shot h x z u v = shot h z x v u := by
  simp only [shot,pinLaw,mul_comm (wingTrial h x u),and_comm (a := PinIn h u),
    jointScore_swap (point h u)]

theorem offer_swap (x z : Site L) : offerMass h x z = offerMass h z x := by
  unfold offerMass
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => shot_swap _ _ _ _

theorem shot_top {x z u v : Site L} (hp : 0 < h) :
    shot h x z u v ≤ ((237/1000)/h)^6 *
      (pinFactor (point h x) (point h z) * bell (1680/649) (point h v-offsetV (point h x) (point h z))) *
      bell (59/22) (point h u-offsetU (point h x) (point h v)) / h^6 := by
  rw [mul_assoc (((237/1000)/h)^6),← score_complete]
  by_cases he : PinIn h u ∧ PinIn h v
  · rw [shot,pinLaw,ite_eq_left he,wingTrial,wingTrial]
    exact le_of_eq (by ring)
  rw [shot,pinLaw,ite_eq_right he,zero_div,mul_zero]
  exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg
    (mul_nonneg (bell_pos _ _).le (bell_pos _ _).le) (jointScore_pos _ _).le)) (by positivity)

theorem shot_margin {x z : Site L} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (hx : Inside 12 (point h x)) (hz : Inside 12 (point h z)) (v : Site L) :
    ∑ u, shot h x z u v ≤
      (offerMass h x z * (79/100) / h^3) *
        bell (1680/649) (point h v-offsetV (point h x) (point h z)) := by
  have hp : 0 < h := by linarith only [hh]
  have hg : ∀ a, ∑ z : Coord L, lineG h (59/22) a z ≤ 1085/1000*h := by
    intro a
    apply (line_ceiling L hh (by norm_num) (by norm_num) (u := 1084/1000)
      (by norm_num) (by linarith only [Real.pi_lt_d4]) a).trans
    linarith only [hh]
  have hu := bell_sum L hg (offsetU (point h x) (point h v))
  have hf := offer_fold hh hl hx hz
  have h₁ := pinFactor_pos (point h x) (point h z)
  have h₂ := bell_pos (1680/649) (point h v-offsetV (point h x) (point h z))
  apply (sum_le_sum (s := univ) fun u _ => shot_top (x := x) (z := z) (u := u) (v := v) hp).trans
  rw [← sum_div,← Finset.mul_sum]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
    (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (by norm_num)) (by positivity)) h₂.le)
  field_simp
  norm_num

end

section

variable {n : ℕ} {h g : ℝ}

theorem glide (a b m : Vec3) (he : sizeSq b ≤ 96/1000) :
    bell (1680/649) (a-m) ≤ 167/100 * bell (17/10) (a-b-m) := by
  have he' : Real.exp (1/2) ≤ 167/100 :=
    (le_highExp 0 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by norm_num)).trans
      (by norm_num [highExp,lowExp])
  apply le_trans _ (mul_le_mul_of_nonneg_right he' (bell_pos _ _).le)
  rw [bell,bell,← Real.exp_add,Real.exp_le_exp]
  apply le_trans _ (add_le_add_left
    (show 51/10 * sizeSq b ≤ 1/2 by linarith only [he]) _)
  simp only [sizeSq,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Pi.sub_apply]
  linarith only [sq_nonneg ((a j-m j)+2*b j),sq_nonneg (a j-m j)]

def movingBell (h : ℝ) (m : Vec3) (x : Site L) :=
  132/100/h^3 * bell (17/10) (point h x - m)

theorem moving_nn (hp : 0 < h) (m : Vec3) (x : Site L) :
    0 ≤ movingBell h m x := mul_nonneg (by positivity) (bell_pos _ _).le

theorem moving_mass (L : ℕ) (hh : 5000 ≤ h) (m : Vec3) :
    ∑ x : Site L, movingBell h m x ≤ 34/10 := by
  have hp : 0 < h := by linarith only [hh]
  have hg : ∀ a, ∑ z : Coord L, lineG h (17/10) a z ≤ 1368/1000*h := by
    intro a
    apply (line_ceiling L hh (by norm_num) (by norm_num) (u := 1367/1000)
      (by norm_num) (by linarith only [Real.pi_lt_d4]) a).trans
    linarith only [hh]
  simp only [movingBell,← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (bell_sum L hg m) (by positivity))
  field_simp
  norm_num

theorem offer_nn (hp : 0 < h) (x z : Site L) : 0 ≤ offerMass h x z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => shot_nn hp

theorem shot_travel {x z : Site L} (hh : 5000 ≤ h) (hl : 512*h ≤ L+3)
    (hx : Inside 12 (point h x)) (hz : Inside 12 (point h z)) (v y : Site L)
    (hy : CoreIn h y) (hr : sizeSq (point h y) ≤ 96/1000) :
    ∑ u, shot h x z u v ≤ offerMass h x z * movingBell h
      (offsetV (point h x) (point h z)) (v-y) := by
  have hp : 0 < h := by linarith only [hh]
  have ht := offer_nn hp x z
  let m := offsetV (point h x) (point h z)
  by_cases hv : PinIn h v
  · apply (shot_margin hh hl hx hz v).trans
    apply le_trans (mul_le_mul_of_nonneg_left (glide (point h v) _ _ hr) (by positivity))
    rw [movingBell,point_diff hp hl hv hy (by norm_num),← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (bell_pos _ _).le
    field_simp
    linarith only [ht]
  simp only [shot,pinLaw,hv,and_false,ite_false,zero_div,mul_zero,sum_const_zero]
  exact mul_nonneg ht (moving_nn hp _ _)

end

end BH

end

/-!
## Contact with one fixed path on the central arc
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L : ℕ}

section

theorem peak_piece {v δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/40) :
    δ*peakCap v ≤ (104/100)*δ*early (2/5) v + 56/100 *
      (1/Real.sqrt (max (2/5) v) - 1/Real.sqrt (max (2/5) (v+δ))) := by
  rcases le_total v (2/5) with hv|hv
  · have hm : 63/100 ≤ Real.sqrt (2/5) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [early,ite_eq_left hv,mul_one]
    apply le_add_of_le_of_nonneg
    · rw [mul_comm _ δ]
      apply mul_le_mul_of_nonneg_left _ hd
      rw [peakCap,max_eq_left hv,div_le_iff₀ (by positivity)]
      linarith only [hm]
    apply mul_nonneg (by norm_num)
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by rw [max_eq_left hv];positivity)
      (Real.sqrt_le_sqrt (max_le_max_left _ (by linarith only [hd])))
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (by unfold early;split <;> norm_num))
  rw [peakCap,max_eq_right hv,max_eq_right (by linarith only [hv,hd] : 2/5 ≤ v+δ)]
  have hp : 0 < v := by linarith only [hv]
  let a := Real.sqrt v
  let b := Real.sqrt (v+δ)
  have ha : 0 < a := by unfold a;positivity
  have hb : 0 < b := by unfold b;positivity
  have he : a^2 = v := Real.sq_sqrt hp.le
  have hf : b^2 = v+δ := Real.sq_sqrt (by positivity)
  have hx : b ≤ 104/100*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he,hf]
    linarith only [hv,hd']
  have hh : 26/100 * (b+a)*b ≤ 56/100*a^2 := by
    linarith only [mul_le_mul_of_nonneg_right hx hb.le,mul_le_mul_of_nonneg_right hx ha.le,
      sq_nonneg a]
  change δ*(26/100/(v*a)) ≤ 56/100*(1/a-1/b)
  rw [← he]
  field_simp
  have hy : (b-a)*(b+a) = δ := by linarith only [he,hf]
  have hz : a ≤ b := Real.sqrt_le_sqrt (by linarith only [hd])
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hz),
    congrArg (fun x => x*b) hy]

end

section

variable {n : ℕ} {h g : ℝ}

theorem peak_grid {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/40) (n : ℕ) :
    ∑ i : Fin n, δ * peakCap (i.val*δ) ≤ 134/100 := by
  let f := fun i : ℕ => 1/Real.sqrt (max (2/5) (i*δ))
  have he (i : ℕ) : δ * peakCap (i*δ) ≤
      104/100*(δ*early (2/5) (i*δ)) + 56/100*(f i - f (i+1)) := by
    simpa only [f,Nat.cast_add_one,add_mul,one_mul,mul_assoc] using peak_piece (v := i*δ) hd hd'
  have hp := sum_le_sum (s := range n) fun i _ => he i
  rw [sum_add_distrib,← mul_sum (a := (104/100:ℝ)),← mul_sum (a := (56/100:ℝ)),sum_range_sub'] at hp
  rw [Fin.sum_univ_eq_sum_range (fun i => δ * peakCap (i*δ))]
  apply hp.trans
  have hh := early_grid (by norm_num : (0:ℝ) ≤ 2/5) hd n
  rw [Fin.sum_univ_eq_sum_range (fun i => δ * early (2/5) (i*δ))] at hh
  have h₀ : f 0 ≤ 100/63 := by
    have hm : 63/100 ≤ Real.sqrt (2/5) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    simp only [f,Nat.cast_zero,zero_mul,max_eq_left (by norm_num : (0:ℝ) ≤ 2/5)]
    exact (one_div_le_one_div_of_le (by norm_num) hm).trans (by norm_num)
  have hn : 0 ≤ f n := by unfold f;positivity
  linarith only [hh,h₀,hn,hd']

theorem Arc.fly_peak (R : Arc L n h g) {x y : Site L} (hf : R.Fit x y)
    (i : MomentPair n) (z : Site L) :
    exposure (R.fly x y) i z ≤ 1000/999 * peakCap (markTime R.δ i) := by
  have h₂ := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left
    (R.fly_le hf a) (show 0 ≤ sameSite (readAt L i a) z by unfold sameSite;split <;> simp)
  simp only [mul_left_comm _ (1000/999:ℝ),← Finset.mul_sum] at h₂
  apply h₂.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (exposure_arch R.coupl R.step_pos.le R.r x y i z)
  exact peak_le R.hsize R.room (by rw [markTime_eq,R.total];exact R.duration)
    (by rw [markTime_eq,R.total];exact R.extent) (by have := R.step_pos;positivity)
    (by have := R.step_pos;positivity) (by rw [markTime_eq,R.total];exact hf.2) z

theorem Frame.small_step (F : Frame L n h g) : F.inner.δ ≤ 1/40 := by
  have he : F.inner.δ = F.wing.δ / 11 := by
    change innerTick h/n = wingTick h/n/11
    unfold innerTick wingTick;ring
  rw [he]
  have hf : F.wing.δ ≤ 1/4 := F.fine
  linarith only [hf]

theorem Frame.pair_peak (F : Frame L n h g) {x y : Site L} (hf : F.inner.Fit x y)
    (b : Film L n) : F.inner.against x y b ≤ 27/10*g := by
  let R := F.inner
  have he := sum_le_sum (s := univ) fun i => fun _ =>
    mul_le_mul_of_nonneg_left (R.fly_peak hf i (readAt L i b))
      (show 0 ≤ R.δ/2 by have := R.step_pos;positivity)
  simp only [mul_left_comm (R.δ/2) (1000/999:ℝ),← Finset.mul_sum (a := (1000/999:ℝ))] at he
  have hp := double_clock R.step_pos.le n peakCap (fun v _ => (peakCap_pos v).le)
    (peakCap_anti.antitoneOn _)
  have hq := peak_grid R.step_pos.le F.small_step n
  rw [Arc.against,Arc.seg,exposure_cost,mul_comm _ g]
  exact mul_le_mul_of_nonneg_left (by linarith only [he,hp,hq]) F.coupl

end

end BH

end
