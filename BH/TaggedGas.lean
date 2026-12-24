module

public import BH.Pins

/-!
# Joint resampling of marked paths with pair repulsion
-/

@[expose] public section
noncomputable section

/-!
## One-site estimates under repulsive tilts
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

def OneSiteBound (p : κ → Law Ω) (f : (κ → Ω) → ℝ) (i : κ) (c : ℝ) :=
  ∀ (A : κ → Ω) (v : Ω → ℝ), (∀ x, 0 ≤ v x) →
    (p i).avg (fun a => f (Function.update A i a)*v a) ≤
      (p i).avg (fun a => f (Function.update A i a)) * (c * (p i).avg v)

namespace OneSiteBound

variable {p : κ → Law Ω} {f : (κ → Ω) → ℝ} {i : κ} {c : ℝ}

theorem test (h : OneSiteBound p f i c) (v : Ω → ℝ) (hv : ∀ a, 0 ≤ v a)
    (w : (κ → Ω) → ℝ) (hw : ∀ A, 0 ≤ w A)
    (hi : ∀ A b, w (Function.update A i b) = w A) :
    (Law.pi p).avg (fun A => f A*w A*v (A i)) ≤
      (Law.pi p).avg (fun A => f A*w A) * (c*(p i).avg v) := by
  rw [Law.pi_update p i (fun A => f A*w A*v (A i)), Law.pi_update p i (fun A => f A*w A),
    ← Law.mul]
  apply Law.mono
  intro A
  have he (a) : f (Function.update A i a) * w A * v a =
      f (Function.update A i a)*v a*w A := mul_right_comm _ _ _
  simp only [hi,Function.update_self,he,Law.mul]
  rw [mul_right_comm _ (w A)]
  exact mul_le_mul_of_nonneg_right (h A v hv) (hw A)

theorem one (h : OneSiteBound p f i c) (v : Ω → ℝ) (hv : ∀ a, 0 ≤ v a) :
    (Law.pi p).avg (fun A => f A*v (A i)) ≤
      (Law.pi p).avg f * (c*(p i).avg v) := by
  simpa only [mul_one] using h.test v hv (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => rfl)

theorem many {I : Finset κ} {c : κ → ℝ} (hc : ∀ i ∈ I, 0 ≤ c i)
    (h : ∀ i ∈ I, OneSiteBound p f i (c i))
    (v : κ → Ω → ℝ) (hv : ∀ i ∈ I, ∀ a, 0 ≤ v i a) :
    (Law.pi p).avg (fun A => f A*(∏ i ∈ I, v i (A i))) ≤
      (Law.pi p).avg f * (∏ i ∈ I, c i*(p i).avg (v i)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let w := fun A : κ → Ω => ∏ j ∈ I, v j (A j)
    have hh : ∀ j ∈ I, j ∈ insert i I := fun _ hj => mem_insert_of_mem hj
    have ht := (h i (mem_insert_self i I)).test (v i) (hv i (mem_insert_self i I)) w
      (fun _ => prod_nonneg fun j hj => hv j (hh j hj) _)
      (fun _ _ => prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])
    simp only [prod_insert hi, ← mul_assoc,mul_right_comm _ (v i _)]
    apply ht.trans
    rw [mul_assoc ((Law.pi p).avg f) (c i),mul_right_comm ((Law.pi p).avg f) (c i* _)]
    exact mul_le_mul_of_nonneg_right (ih (fun j hj => hc j (hh j hj))
      (fun j hj => h j (hh j hj)) (fun j hj => hv j (hh j hj)))
      (mul_nonneg (hc _ (mem_insert_self _ _)) ((p i).nonneg (hv i (mem_insert_self _ _))))

end OneSiteBound

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

theorem exp_increment {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1/1000) :
    Real.exp x ≤ 1+1001/1000*x := by
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := x)
    (by rw [abs_of_nonneg h];linarith only [hu]))).2
  nlinarith only [he,hu,h]

theorem OneSiteBound.fee {p : κ → Law Ω} {f : (κ → Ω) → ℝ}
    {I : Finset κ} (hp : ∀ A, 0 ≤ f A) (v : κ → Ω → ℝ)
    (hv : ∀ i ∈ I, ∀ a, 0 ≤ v i a) (hu : ∀ i ∈ I, ∀ a, v i a ≤ 1/1000)
    (h : ∀ i ∈ I, OneSiteBound p f i (143/100) ∨ ∀ a, v i a = 0) :
    (Law.pi p).avg (fun A => f A*Real.exp (∑ i ∈ I, v i (A i))) ≤
      (Law.pi p).avg f * Real.exp (144/100*(∑ i ∈ I, (p i).avg (v i))) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let w := fun A : κ → Ω => Real.exp (∑ j ∈ I, v j (A j))
    have hh : ∀ j ∈ I, j ∈ insert i I := fun _ hj => mem_insert_of_mem hj
    have hl := ih (fun j hj => hv j (hh j hj)) (fun j hj => hu j (hh j hj))
      (fun j hj => h j (hh j hj))
    rw [sum_insert hi,add_comm,mul_add,Real.exp_add,← mul_assoc]
    have h₁ : (Law.pi p).avg (fun A => f A*Real.exp (∑ j ∈ insert i I, v j (A j))) ≤
        (Law.pi p).avg (fun A => f A*w A) * (1+144/100*(p i).avg (v i)) := by
      rcases h _ (mem_insert_self _ _) with h₁|h₁
      · have ht := h₁.test (fun a => Real.exp (v i a)-1)
          (fun _ => sub_nonneg.mpr (Real.one_le_exp (hv i (mem_insert_self i I) _))) w
          (fun _ => (Real.exp_pos _).le) (fun _ _ => congrArg Real.exp (sum_congr rfl
            (fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])))
        have he := (p i).mono (fun a => (sub_le_iff_le_add'.mpr
          (exp_increment (hv _ (mem_insert_self _ _) a) (hu _ (mem_insert_self _ _) a))))
        rw [Law.smul] at he
        have hw := mul_le_mul_of_nonneg_left (show 143/100 *
            (p i).avg (fun a => Real.exp (v i a)-1) ≤ 144/100*(p i).avg (v i)
          by linarith only [he,(p i).nonneg (hv i (mem_insert_self i I))])
          (show 0 ≤ (Law.pi p).avg (fun A => f A*w A) from
            Law.nonneg _ fun A => mul_nonneg (hp _) (Real.exp_pos _).le)
        simp only [mul_sub,mul_one,Law.sub] at ht hw
        simp only [sum_insert hi,Real.exp_add,w] at *
        simp only [mul_comm (Real.exp (v i _)),← mul_assoc]
        linarith only [ht,hw]
      simp [show v i = fun _ => 0 from funext h₁,w,hi,Law.const]
    apply h₁.trans
    exact mul_le_mul hl (by rw [add_comm];exact Real.add_one_le_exp _)
      (add_nonneg zero_le_one (mul_nonneg (by norm_num) ((p i).nonneg (hv i (mem_insert_self _ _)))))
      (mul_nonneg ((Law.pi p).nonneg hp) (Real.exp_pos _).le)

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

theorem exp_357 : Real.exp (357/1000) ≤ 143/100 :=
  (le_highExp 0 (by norm_num : (0:ℝ) ≤ 357/1000) (by norm_num) (by norm_num)).trans
    (by norm_num [highExp,lowExp])

omit [Fintype κ] in
theorem OneSiteBound.from_cost {p : κ → Law Ω} {f : (κ → Ω) → ℝ} {i : κ}
    (h : ∀ A, ∃ (s : ℝ) (u : Ω → ℝ), 0 < s ∧ (∀ a, 0 ≤ u a) ∧
      (∀ a, f (Function.update A i a) = s*Real.exp (-u a)) ∧ (p i).avg u ≤ 357/1000) :
    OneSiteBound p f i (143/100) := by
  intro A v hv
  obtain ⟨s,u,hs,hu,hf,he⟩ := h A
  have ha := (p i).jensen_fee (fun _ => 1) (fun _ => zero_lt_one) u
    (c := 357/1000) (by simpa only [Law.const,one_mul] using he)
  simp only [Law.const,one_mul] at ha
  have hb := ha.trans (mul_le_mul_of_nonneg_right exp_357
    ((p i).nonneg fun _ => (Real.exp_pos _).le))
  simp only [hf,Law.smul]
  have hn := (p i).nonneg hv
  apply ((p i).mono (k := fun a => s*v a) fun a => mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hs.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hu a)))) (hv a)).trans
  rw [Law.smul]
  linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hs.le hn)]

theorem OneSiteBound.lazy {p : κ → Law Ω} {f : (κ → Ω) → ℝ} {i : κ} {c : ℝ}
    {v : Ω → ℝ} (hv : ∀ a, 0 ≤ v a) (h : OneSiteBound p f i c ∨ ∀ a, v a = 0) :
    (Law.pi p).avg (fun A => f A*v (A i)) ≤
      (Law.pi p).avg f * (c*(p i).avg v) := by
  rcases h with h|h
  · exact h.one v hv
  simp only [show v = fun _ => 0 from funext h,mul_zero,Law.const,le_refl]

theorem OneSiteBound.linear {p : κ → Law Ω} {f : (κ → Ω) → ℝ}
    {I : Finset κ} (v : κ → Ω → ℝ)
    (hv : ∀ i ∈ I, ∀ a, 0 ≤ v i a)
    (h : ∀ i ∈ I, OneSiteBound p f i (143/100) ∨ ∀ a, v i a = 0) :
    (Law.pi p).avg (fun A => f A*(∑ i ∈ I, v i (A i))) ≤
      (Law.pi p).avg f * (143/100*(∑ i ∈ I, (p i).avg (v i))) := by
  simpa only [← Law.sum,← Finset.mul_sum] using
    sum_le_sum (s := I) fun i hi => OneSiteBound.lazy (hv i hi) (h i hi)

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

theorem OneSiteBound.two {p : κ → Law Ω} {f : (κ → Ω) → ℝ} {i j : κ} {c : ℝ}
    (hc : 0 ≤ c) (hd : i ≠ j)
    (v : Ω → Ω → ℝ) (hv : ∀ a b, 0 ≤ v a b)
    (h : OneSiteBound p f i c ∧ OneSiteBound p f j c ∨ ∀ a b, v a b = 0) :
    (Law.pi p).avg (fun A => f A*v (A i) (A j)) ≤
      (Law.pi p).avg f * (c^2*(p i).avg (fun a => (p j).avg (v a))) := by
  rcases h with ⟨hi,hj⟩|he
  · have ht : (Law.pi p).avg (fun A => f A*v (A i) (A j)) ≤
        (Law.pi p).avg (fun A => f A*(p j).avg (v (A i))) * c := by
      rw [Law.pi_update p j (fun A => f A*v (A i) (A j)),
        Law.pi_update p j (fun A => f A*(p j).avg (v (A i))), ← Law.mul]
      apply Law.mono
      intro A
      simp only [Function.update_of_ne hd, Function.update_self,Law.mul]
      apply (hj A (v (A i)) (hv _)).trans_eq
      ring
    exact ht.trans ((mul_le_mul_of_nonneg_right (hi.one
      (fun a => (p j).avg (v a)) (fun _ => (p j).nonneg (hv _))) hc).trans_eq (by ring))
  simp only [show v = fun _ _ => 0 from funext fun a => funext (he a),
    Law.const,mul_zero,le_refl]

theorem OneSiteBound.block {p : κ → Law Ω} {f : (κ → Ω) → ℝ}
    {I J : Finset κ} (hd : Disjoint I J) (v : κ → κ → Ω → Ω → ℝ)
    (hv : ∀ i ∈ I, ∀ j ∈ J, ∀ a b, 0 ≤ v i j a b)
    (h : ∀ i ∈ I, ∀ j ∈ J,
      OneSiteBound p f i (143/100) ∧ OneSiteBound p f j (143/100) ∨ ∀ a b, v i j a b = 0) :
    (Law.pi p).avg (fun A => f A*(∑ i ∈ I, ∑ j ∈ J, v i j (A i) (A j))) ≤
      (Law.pi p).avg f * ((143/100)^2*
        (∑ i ∈ I, ∑ j ∈ J, (p i).avg (fun a => (p j).avg (v i j a)))) := by
  simpa only [← Law.sum,← Finset.mul_sum] using
    sum_le_sum (s := I) fun i hi => sum_le_sum (s := J) fun j hj =>
      OneSiteBound.two (by norm_num : (0:ℝ) ≤ 143/100)
        (ne_of_mem_of_not_mem hi (disjoint_left.mp hd.symm hj))
        (v i j) (hv i hi j hj) (h i hi j hj)

end

end BH

end

/-!
## Separation of two histories and their common labels
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

structure Gas (κ Ω : Type) where
  v : κ → κ → Ω → Ω → ℝ
  nn : ∀ i j a b, 0 ≤ v i j a b
  flip : ∀ i j a b, v i j a b = v j i b a
  diag : ∀ i a b, v i i a b = 0

namespace Gas

variable (G : Gas κ Ω) (I J : Finset κ)

def cross (A : κ → Ω) := ∑ i ∈ I, ∑ j ∈ J, G.v i j (A i) (A j)

def internal (A : κ → Ω) := G.cross I I A / 2

omit [Fintype κ] [Fintype Ω] in
theorem cross_nn (A : κ → Ω) : 0 ≤ G.cross I J A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => G.nn _ _ _ _

omit [Fintype κ] [Fintype Ω] in
theorem internal_nn (A : κ → Ω) : 0 ≤ G.internal I A :=
  div_nonneg (G.cross_nn I I A) (by norm_num)

omit [Fintype κ] [Fintype Ω] in
theorem symmetry (A : κ → Ω) : G.cross I J A = G.cross J I A := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => G.flip _ _ _ _

variable {I J}

omit [Fintype κ] [Fintype Ω] in
theorem split {U : Finset κ} (h : Disjoint I J) (A : κ → Ω) :
    G.cross (I ∪ J) U A = G.cross I U A + G.cross J U A :=
  sum_union h

omit [Fintype κ] [Fintype Ω] in
theorem internal_union (h : Disjoint I J) (A : κ → Ω) :
    G.internal (I ∪ J) A = G.internal I A + G.internal J A + G.cross I J A := by
  unfold internal
  rw [G.split h,G.symmetry I,G.symmetry J,G.split h,G.split h,G.symmetry J I]
  ring

omit [Fintype κ] [Fintype Ω] in
theorem internal_mem {i : κ} (hi : i ∈ I) (A : κ → Ω) :
    G.internal I A = G.internal (I.erase i) A + ∑ j ∈ I, G.v i j (A i) (A j) := by
  have hd : Disjoint {i} (I.erase i) := disjoint_singleton_left.mpr (notMem_erase _ _)
  have he := G.internal_union hd A
  rw [singleton_union,insert_erase hi] at he
  conv_rhs => rhs;rw [← sum_erase_add _ _ hi]
  simpa only [internal,cross,sum_singleton,G.diag,zero_div,zero_add,add_zero] using he

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

def pure (I : Finset κ) (d : κ → Ω → ℝ) (A : κ → Ω) :=
  Real.exp (-(∑ i ∈ I, d i (A i) + G.internal I A))

def sea (U I J : Finset κ) (d : κ → Ω → ℝ) (A : κ → Ω) :=
  Real.exp (-((∑ i ∈ U, d i (A i)) + G.internal I A + G.internal J A))

omit [Fintype κ] [Fintype Ω] in
theorem pure_pos (I : Finset κ) (d : κ → Ω → ℝ) (A : κ → Ω) : 0 < G.pure I d A :=
  Real.exp_pos _

omit [Fintype κ] [Fintype Ω] in
theorem sea_pos (U I J : Finset κ) (d : κ → Ω → ℝ) (A : κ → Ω) : 0 < G.sea U I J d A :=
  Real.exp_pos _

omit [Fintype κ] [Fintype Ω] in
theorem internal_local (I : Finset κ) : Knows I (G.internal I) := by
  intro A B he
  unfold internal cross
  congr 1
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [he i hi,he j hj]

omit [Fintype κ] [Fintype Ω] in
theorem pure_local (I : Finset κ) (d : κ → Ω → ℝ) : Knows I (G.pure I d) := by
  intro A B he
  rw [pure,pure,G.internal_local I A B he,sum_congr rfl (fun i hi => congrArg (d i) (he i hi))]

omit [Fintype κ] [Fintype Ω] in
theorem internal_drop {i : κ} (hi : i ∈ I) (A : κ → Ω) (a : Ω) :
    G.internal I (Function.update A i a) =
      G.internal (I.erase i) A + ∑ j ∈ I, G.v i j a (A j) := by
  rw [G.internal_mem hi,Function.update_self,
    G.internal_local _ _ A (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : j=i
  · simp [h,G.diag]
  rw [Function.update_of_ne h]

omit [Fintype κ] [Fintype Ω] in
theorem internal_skip {i : κ} (hi : i ∉ I) (A : κ → Ω) (a : Ω) :
    G.internal I (Function.update A i a) = G.internal I A :=
  G.internal_local _ _ A (fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _)

omit [Fintype κ] [Fintype Ω] in
theorem sea_flip (U I J : Finset κ) (d : κ → Ω → ℝ) :
    G.sea U I J d = G.sea U J I d := by
  ext;unfold sea;ring_nf

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

structure Trio (U I J C : Finset κ) : Prop where
  parts : U = I ∪ J ∪ C
  ij : Disjoint I J
  ic : Disjoint I C
  jc : Disjoint J C

namespace Trio

variable {U I J C : Finset κ}

omit [Fintype κ] in
theorem swap (t : Trio U I J C) : Trio U J I C :=
  ⟨by rw [t.parts,union_comm I],t.ij.symm,t.jc,t.ic⟩

omit [Fintype κ] in
theorem left (t : Trio U I J C) : I ⊆ U := by
  rw [t.parts];exact subset_union_left.trans subset_union_left

omit [Fintype κ] in
theorem common (t : Trio U I J C) : C ⊆ U := by
  rw [t.parts];exact subset_union_right

omit [Fintype κ] in
theorem end_disjoint (t : Trio U I J C) : Disjoint (I ∪ J) C :=
  disjoint_union_left.mpr ⟨t.ic,t.jc⟩

omit [Fintype κ] in
theorem side_disjoint (t : Trio U I J C) : Disjoint (I ∪ C) J :=
  disjoint_union_left.mpr ⟨t.ij,t.jc.symm⟩

variable (t : Trio U I J C)

include t in
omit [Fintype κ] in
theorem total (f : κ → ℝ) : (∑ i ∈ U, f i) =
    (∑ i ∈ I, f i)+(∑ i ∈ J, f i)+(∑ i ∈ C, f i) := by
  rw [t.parts,sum_union t.end_disjoint,sum_union t.ij]

include t in
omit [Fintype κ] [Fintype Ω] in
theorem internal (G : Gas κ Ω) (A : κ → Ω) :
    G.internal U A = G.internal I A + G.internal J A + G.cross I J A +
      G.internal C A + G.cross C (I ∪ J) A := by
  rw [t.parts,G.internal_union t.end_disjoint,G.internal_union t.ij,G.symmetry (I ∪ J)]

include t in
omit [Fintype κ] [Fintype Ω] in
theorem factored (G : Gas κ Ω) (d : κ → Ω → ℝ) (A : κ → Ω) :
    G.sea U I J d A = G.pure I d A * G.pure J d A * ∏ i ∈ C, Real.exp (-d i (A i)) := by
  rw [Gas.sea,t.total,Gas.pure,Gas.pure,← Real.exp_sum,← Real.exp_add,← Real.exp_add,
    sum_neg_distrib]
  congr 1
  ring

include t in
theorem factored_avg (G : Gas κ Ω) (d : κ → Ω → ℝ) (p : κ → Law Ω) :
    (Law.pi p).avg (G.sea U I J d) = (Law.pi p).avg (G.pure I d) *
      (Law.pi p).avg (G.pure J d) * ∏ i ∈ C, (p i).avg (fun a => Real.exp (-d i a)) := by
  simp_rw [show G.sea U I J d = _ from funext (t.factored G d)]
  have he : Knows (I ∪ J) (fun A => G.pure I d A * G.pure J d A) :=
    fun A B h => congrArg₂ (·*·)
      ((G.pure_local I d).extends_to subset_union_left A B h)
      ((G.pure_local J d).extends_to subset_union_right A B h)
  have hc : Knows C (fun A => ∏ i ∈ C, Real.exp (-d i (A i))) :=
    fun _ _ h => prod_congr rfl fun i hi => by rw [h i hi]
  rw [Law.pi_indep _ t.end_disjoint he hc,Law.pi_indep _ t.ij (G.pure_local _ _) (G.pure_local _ _),
    Law.pi_subprod p C (fun i a => Real.exp (-d i a))]

end Trio

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

def flow (p : κ → Law Ω) (i j : κ) (b : Ω) := (p i).avg (fun a => G.v i j a b)

def Small (U : Finset κ) (p : κ → Law Ω) (i : κ) :=
  ∀ A : κ → Ω, ∑ j ∈ U, G.flow p i j (A j) ≤ 1/10000

omit [Fintype κ] in
theorem flow_nn (p : κ → Law Ω) (i j : κ) (b : Ω) : 0 ≤ G.flow p i j b :=
  Law.nonneg _ fun _ => G.nn _ _ _ _

omit [Fintype κ] in
theorem small_subset {i : κ} (h : G.Small U p i) {S : Finset κ} (hs : S ⊆ U)
    (A : κ → Ω) : ∑ j ∈ S, G.flow p i j (A j) ≤ 1/10000 :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => G.flow_nn _ _ _ _)).trans (h A)

omit [Fintype κ] [Fintype Ω] in
theorem incident {i : κ} (hi : i ∈ U) (t : Trio U I J C) (A : κ → Ω) :
    ∃ S ⊆ U, ∃ k : ℝ, ∀ a,
      G.sea U I J d (Function.update A i a) =
        Real.exp k * Real.exp (-(d i a + ∑ j ∈ S, G.v i j a (A j))) := by
  have he (a) : (∑ j ∈ U, d j (Function.update A i a j)) =
      (∑ j ∈ U.erase i, d j (A j)) + d i a := by
    rw [← sum_erase_add _ _ hi,Function.update_self]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  by_cases ha : i ∈ I
  · refine ⟨I,t.left,-((∑ j ∈ U.erase i, d j (A j)) +
      G.internal (I.erase i) A + G.internal J A),fun a => ?_⟩
    rw [sea,he,G.internal_drop ha,G.internal_skip (disjoint_left.mp t.ij ha),← Real.exp_add]
    congr 1
    ring
  by_cases hb : i ∈ J
  · refine ⟨J,t.swap.left,-((∑ j ∈ U.erase i, d j (A j)) +
      G.internal I A + G.internal (J.erase i) A),fun a => ?_⟩
    rw [sea,he,G.internal_skip ha,G.internal_drop hb,← Real.exp_add]
    congr 1
    ring
  refine ⟨∅,empty_subset _, -((∑ j ∈ U.erase i, d j (A j)) +
    G.internal I A + G.internal J A),fun a => ?_⟩
  rw [sea,he,G.internal_skip ha,G.internal_skip hb,sum_empty,add_zero,← Real.exp_add]
  congr 1
  ring

omit [Fintype κ] in
theorem mild (t : Trio U I J C) {i : κ} (hi : i ∈ U) (hs : G.Small U p i)
    (hd : ∀ a, 0 ≤ d i a) (hc : (p i).avg (d i) ≤ 300/1000) :
    OneSiteBound p (G.sea U I J d) i (143/100) := by
  apply OneSiteBound.from_cost
  intro A
  obtain ⟨S,hS,k,hk⟩ := G.incident (d := d) hi t A
  refine ⟨_,_,Real.exp_pos k,fun a => add_nonneg (hd a)
    (sum_nonneg (s := S) fun _ _ => G.nn _ _ _ _),hk,?_⟩
  rw [Law.add,Law.sum _ S (fun j a => G.v i j a (A j))]
  exact (add_le_add hc (G.small_subset hs hS A)).trans (by norm_num)

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

def line (U : Finset κ) (A : κ → Ω) (i : κ) := ∑ j ∈ U, G.v i j (A i) (A j)

theorem row_bound {f : (κ → Ω) → ℝ} {i : κ} (hf : ∀ A, 0 ≤ f A)
    (hi : OneSiteBound p f i (143/100)) (hs : G.Small U p i) :
    (Law.pi p).avg (fun A => f A * G.line U A i) ≤
      (Law.pi p).avg f * (143/100 * (1/10000)) := by
  rw [Law.pi_update p i (fun A => f A*G.line U A i),Law.pi_update p i f,← Law.mul]
  apply Law.mono
  intro A
  let v := fun a => ∑ j ∈ U, G.v i j a (A j)
  have hv (a) : G.line U (Function.update A i a) i = v a := by
    unfold line v
    rw [Function.update_self]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j=i
    · simp [h,G.diag]
    rw [Function.update_of_ne h]
  simp only [hv]
  apply (hi A v (fun _ => sum_nonneg fun _ _ => G.nn _ _ _ _)).trans
  apply mul_le_mul_of_nonneg_left _ ((p i).nonneg fun _ => hf _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold v
  rw [Law.sum _ U (fun j a => G.v i j a (A j))]
  exact hs A

omit [Fintype κ] [Fintype Ω] in
theorem periphery (t : Trio U I J C) (A : κ → Ω) :
    G.internal C A + G.cross C (I ∪ J) A ≤ ∑ i ∈ C, G.line U A i := by
  change _ ≤ G.cross C U A
  rw [G.symmetry C U,t.parts,G.split t.end_disjoint,G.symmetry _ C]
  unfold internal
  linarith only [G.cross_nn C C A]

theorem rim_bound {f : (κ → Ω) → ℝ} (t : Trio U I J C)
    (hf : ∀ A, 0 ≤ f A)
    (hi : ∀ i ∈ C, OneSiteBound p f i (143/100)) (hs : ∀ i ∈ C, G.Small U p i) :
    (Law.pi p).avg (fun A => f A*(G.internal C A+G.cross C (I ∪ J) A)) ≤
      (Law.pi p).avg f * (15/10^5 * C.card) := by
  have he := sum_le_sum (s := C) fun i h => G.row_bound hf (hi i h) (hs i h)
  rw [sum_const,nsmul_eq_mul,← Law.sum (Law.pi p) C (fun i A => f A*G.line U A i)] at he
  simp_rw [← Finset.mul_sum] at he
  apply ((Law.pi p).mono (fun A => mul_le_mul_of_nonneg_left (G.periphery t A) (hf A))).trans
  apply he.trans
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) C.card) ((Law.pi p).nonneg hf)]

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

structure Shield (U I J C : Finset κ) (d e : κ → Ω → ℝ) (b : κ → ℝ)
    (p : κ → Law Ω) : Prop where
  trio : Trio U I J C
  nn : ∀ i ∈ U, ∀ a, 0 ≤ d i a
  residual : ∀ i ∈ U, ∀ a, 0 ≤ e i a
  small : ∀ i ∈ U, G.Small U p i
  spent : ∀ i ∈ U, (p i).avg (e i) ≤ b i
  held : ∀ i ∈ C, (p i).avg (d i) ≤ 300/1000
  quiet : ∀ i ∈ U, (p i).avg (d i) ≤ 300/1000 ∨ ∀ a, e i a = 0
  link : ∀ i ∈ I, ∀ j ∈ J,
    ((p i).avg (d i) ≤ 300/1000 ∧ (p j).avg (d j) ≤ 300/1000) ∨ ∀ a c, G.v i j a c = 0

namespace Shield

variable {G} {e : κ → Ω → ℝ} {b : κ → ℝ}

omit [Fintype κ] in
theorem flip (a : G.Shield U I J C d e b p) : G.Shield U J I C d e b p where
  trio := a.trio.swap
  nn := a.nn
  residual := a.residual
  small := a.small
  spent := a.spent
  held := a.held
  quiet := a.quiet
  link i hi j hj := (a.link j hj i hi).imp And.symm fun he y z => by rw [G.flip,he]

omit [Fintype κ] in
theorem b_nn (a : G.Shield U I J C d e b p) {i : κ} (hi : i ∈ U) : 0 ≤ b i :=
  ((p i).nonneg (a.residual i hi)).trans (a.spent _ hi)

omit [Fintype κ] in
theorem on_set (a : G.Shield U I J C d e b p) {q : κ → Law Ω} {i : κ} (hi : i ∈ U)
    (hr : q i = p i) (hd : (p i).avg (d i) ≤ 300/1000) :
    OneSiteBound q (G.sea U I J d) i (143/100) := by
  have hs : G.Small U q i := by
    intro A
    simpa only [flow,hr] using (show ∑ j ∈ U, G.flow p i j (A j) ≤ 1/10000 from a.small i hi A)
  exact G.mild a.trio hi hs (a.nn _ hi) (by rwa [hr])

end Shield

end Gas

end

end BH

end

/-!
## Recovering deleted interactions in two overlapping resampling laws
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

variable {G} {e : κ → Ω → ℝ} {b : κ → ℝ} {q : κ → Law Ω}

theorem Shield.excess (a : G.Shield U I J C d e b p) {S : Finset κ}
    (hs : S ⊆ U) (hr : ∀ i ∈ S, q i = p i) :
    (Law.pi q).avg (fun A => G.sea U I J d A * ∑ i ∈ S, e i (A i)) ≤
      (Law.pi q).avg (G.sea U I J d) * (143/100*(∑ i ∈ U, b i)) := by
  apply (OneSiteBound.linear e (fun i hi => a.residual i (hs hi))
    (p := q) (f := G.sea U I J d)
    (fun i hi => (a.quiet i (hs hi)).imp_left (a.on_set (hs hi) (hr i hi)))).trans
  apply mul_le_mul_of_nonneg_left _ ((Law.pi q).pos (G.sea_pos U I J d)).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum (fun i hi => by rw [hr i hi];exact a.spent _ (hs hi))).trans
    (sum_le_sum_of_subset_of_nonneg hs fun _ hi _ => a.b_nn hi)

theorem Shield.margin (a : G.Shield U I J C d e b p) (hr : ∀ i ∈ C, q i = p i) :
    (Law.pi q).avg (fun A => G.sea U I J d A*(G.internal C A+G.cross C (I ∪ J) A)) ≤
      (Law.pi q).avg (G.sea U I J d) * (15/10^5*C.card) := by
  apply G.rim_bound a.trio (fun A => (G.sea_pos _ _ _ _ A).le)
    (fun i hi => a.on_set (a.trio.common hi) (hr i hi) (a.held i hi))
  intro i hi A
  simpa only [flow,hr _ hi] using
    (show ∑ j ∈ U, G.flow p i j (A j) ≤ 1/10000 from a.small i (a.trio.common hi) A)

def removal (G : Gas κ Ω) (I J C S : Finset κ) (e : κ → Ω → ℝ) (A : κ → Ω) :=
  (∑ i ∈ S, e i (A i)) + (G.internal C A + G.cross C (I ∪ J) A) + G.cross I J A

def expense (U C : Finset κ) (b : κ → ℝ) :=
  143/100*(∑ i ∈ U, b i) + 15/10^5*C.card

theorem Shield.restore (a : G.Shield U I J C d e b p) {S : Finset κ}
    (hs : S ⊆ U) (hc : C ⊆ S) (hr : ∀ i ∈ S, q i = p i) {m : ℝ}
    (hx : (Law.pi q).avg (fun A => G.sea U I J d A*G.cross I J A) ≤
      (Law.pi q).avg (G.sea U I J d) * m) :
    (Law.pi q).avg (G.sea U I J d) ≤ Real.exp (expense U C b+m) *
      (Law.pi q).avg (fun A => G.sea U I J d A * Real.exp (-G.removal I J C S e A)) := by
  apply Law.jensen_fee _ _ (G.sea_pos _ _ _ _)
  have he := a.margin (fun i hi => hr i (hc hi))
  simp only [mul_add,Law.add] at he
  simp only [removal,expense,mul_add,Law.add]
  linarith only [a.excess hs hr,he,hx]

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

variable {G} {e : κ → Ω → ℝ} {b : κ → ℝ} {q : κ → Law Ω}

def bill (G : Gas κ Ω) (I J : Finset κ) (p : κ → Law Ω) :=
  ∑ i ∈ I, ∑ j ∈ J, (p i).avg (fun x => (p j).avg (G.v i j x))

omit [Fintype κ] in
theorem bill_flip (G : Gas κ Ω) (I J : Finset κ) (p : κ → Law Ω) :
    G.bill I J p = G.bill J I p := by
  unfold bill
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [Law.swap]
  exact congrArg (p j).avg (funext fun z => congrArg (p i).avg (funext fun x => G.flip i j x z))

omit [Fintype κ] in
theorem bill_nn (G : Gas κ Ω) (I J : Finset κ) (p : κ → Law Ω) : 0 ≤ G.bill I J p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Law.nonneg _ fun _ => Law.nonneg _ fun _ => G.nn _ _ _ _

omit [Fintype κ] [Fintype Ω] in
theorem restored (t : Trio U I J C) (G : Gas κ Ω) (d e : κ → Ω → ℝ) (A : κ → Ω) :
    G.sea U I J d A * Real.exp (-G.removal I J C U e A) = G.pure U (d+e) A := by
  rw [sea,← Real.exp_add,pure,t.internal]
  simp only [Pi.add_apply,sum_add_distrib,removal]
  congr 1
  ring

theorem Shield.full (a : G.Shield U I J C d e b p) :
    (Law.pi p).avg (G.sea U I J d) ≤ Real.exp (expense U C b+(143/100)^2*G.bill I J p) *
      (Law.pi p).avg (G.pure U (d+e)) := by
  simp_rw [show G.pure U (d+e) = _ from funext (fun A => (restored a.trio G d e A).symm)]
  apply a.restore (Subset.refl _) a.trio.common (fun _ _ => rfl)
  exact OneSiteBound.block a.trio.ij G.v (fun i _ j _ => G.nn i j)
    (fun i hi j hj => (a.link _ hi _ hj).imp_left fun he =>
      ⟨a.on_set (a.trio.left hi) rfl he.1,a.on_set (a.trio.swap.left hj) rfl he.2⟩)

omit [Fintype κ] in
theorem Shield.upper (a : G.Shield U I J C d e b p) (A : κ → Ω) :
    G.pure U (d+e) A ≤ G.sea U I J d A := by
  rw [← restored a.trio]
  apply mul_le_of_le_one_right (G.sea_pos _ _ _ _ _).le
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (add_nonneg (add_nonneg (sum_nonneg fun i hi => a.residual i hi _)
      (add_nonneg (G.internal_nn _ _) (G.cross_nn _ _ _))) (G.cross_nn _ _ _)))

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

def fixedOutside (S : Finset κ) (p : κ → Law Ω) (A : κ → Ω) :=
  patch S p (fun i => Law.unit (A i))

def res (S : Finset κ) (p : κ → Law Ω) (A : κ → Ω) := Law.pi (fixedOutside S p A)

omit [Fintype κ] in
theorem fixed_mem {S : Finset κ} {i : κ} (hi : i ∈ S) (p : κ → Law Ω) (A : κ → Ω) :
    fixedOutside S p A i = p i := patch_yes hi _ _

omit [Fintype κ] in
theorem fixed_out {S : Finset κ} {i : κ} (hi : i ∉ S) (p : κ → Law Ω) (A : κ → Ω) :
    fixedOutside S p A i = Law.unit (A i) := patch_no hi _ _

theorem res_avg (S : Finset κ) (p : κ → Law Ω) (A : κ → Ω) (f : (κ → Ω) → ℝ) :
    (res S p A).avg f = (Law.pi p).avg (fun B => f (patch S B A)) := by
  rw [res,fixedOutside,Law.pi_patch]
  simp only [Law.pi_fixed]

theorem res_fubini (S : Finset κ) (p : κ → Law Ω) (f : (κ → Ω) → ℝ) :
    (Law.pi p).avg (fun A => (res S p A).avg f) = (Law.pi p).avg f := by
  simp only [res_avg]
  rw [Law.swap _ _ (fun A B => f (patch S B A)),Law.pi_refresh]

theorem res_congr {S : Finset κ} {A : κ → Ω} (p : κ → Law Ω) {f k : (κ → Ω) → ℝ}
    (h : ∀ B, (∀ i ∉ S, B i = A i) → f B = k B) :
    (res S p A).avg f = (res S p A).avg k := by
  rw [res_avg,res_avg]
  exact congrArg _ (funext fun _ => h _ fun _ hi => patch_no hi _ _)

theorem Trio.factor_res {U I J C : Finset κ} (a : Trio U I J C) (G : Gas κ Ω)
    (d : κ → Ω → ℝ) (p : κ → Law Ω) (A : κ → Ω) :
    (res (I ∪ C) p A).avg (G.sea U I J d) =
      (Law.pi p).avg (G.pure I d) * G.pure J d A *
      ∏ i ∈ C, (p i).avg (fun x => Real.exp (-d i x)) := by
  let r := fixedOutside (I ∪ C) p A
  have ht := Law.pi_local r p (G.pure_local I d) (fun i hi => fixed_mem (mem_union_left _ hi) _ _)
  have hs := Law.pi_local r (fun i => Law.unit (A i)) (G.pure_local J d)
    (fun i hi => fixed_out (disjoint_left.mp a.side_disjoint.symm hi) _ _)
  rw [Law.pi_fixed] at hs
  change (Law.pi r).avg _ = _
  rw [a.factored_avg,ht,hs]
  congr 1
  exact prod_congr rfl fun i hi => by rw [show r i = p i from fixed_mem (mem_union_right _ hi) _ _]

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

variable {G} {e : κ → Ω → ℝ} {b : κ → ℝ} {q : κ → Law Ω}

def touch (G : Gas κ Ω) (I J : Finset κ) (p : κ → Law Ω) (A : κ → Ω) :=
  ∑ i ∈ I, ∑ j ∈ J, G.flow p i j (A j)

omit [Fintype κ] [Fintype Ω] in
theorem partial_removal (t : Trio U I J C) (G : Gas κ Ω) (e : κ → Ω → ℝ)
    (A : κ → Ω) :
    G.removal I J C U e A = G.removal I J C (I ∪ C) e A + ∑ i ∈ J, e i (A i) := by
  rw [removal,t.total,removal,sum_union t.ic];ring

theorem Shield.side (a : G.Shield U I J C d e b p) (A : κ → Ω) :
    (res (I ∪ C) p A).avg (G.sea U I J d) ≤
      Real.exp (expense U C b + 143/100*G.touch I J p A) *
        (res (I ∪ C) p A).avg (fun B => G.sea U I J d B *
          Real.exp (-G.removal I J C (I ∪ C) e B)) := by
  let q := fixedOutside (I ∪ C) p A
  have hr (i) (hi : i ∈ I ∪ C) : q i = p i := fixed_mem hi _ _
  have ht := a.trio
  apply a.restore (q := q) (union_subset ht.left ht.common) subset_union_right hr
  let v := fun (i : κ) (x : Ω) => ∑ j ∈ J, G.v i j x (A j)
  have hx : (Law.pi q).avg (fun B => G.sea U I J d B * G.cross I J B) =
      (Law.pi q).avg (fun B => G.sea U I J d B * ∑ i ∈ I, v i (B i)) := by
    apply res_congr (S := I ∪ C) (A := A) p
    intro B hB
    unfold cross v
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun j hj => by
      rw [hB j (disjoint_left.mp ht.side_disjoint.symm hj)]
  have hv (i) (hi : i ∈ I) : OneSiteBound q (G.sea U I J d) i (143/100) ∨
      ∀ x, v i x = 0 := by
    by_cases hd : (p i).avg (d i) ≤ 300/1000
    · exact Or.inl (a.on_set (ht.left hi) (hr i (mem_union_left _ hi)) hd)
    exact Or.inr fun x => sum_eq_zero fun j hj =>
      (a.link i hi j hj).resolve_left (fun h => hd h.1) x _
  rw [hx]
  apply (OneSiteBound.linear v (fun _ _ _ => sum_nonneg fun _ _ => G.nn _ _ _ _) hv).trans_eq
  have he (i) (hi : i ∈ I) : (q i).avg (v i) = ∑ j ∈ J, G.flow p i j (A j) := by
    rw [hr i (mem_union_left _ hi)]
    exact Law.sum _ J (fun j x => G.v i j x (A j))
  rw [sum_congr rfl he]
  rfl

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

variable {G} {e : κ → Ω → ℝ} {b : κ → ℝ} {q : κ → Law Ω}

def quotient (S : Finset κ) (q p : κ → Law Ω) (z : (κ → Ω) → ℝ) (A : κ → Ω) :=
  (res S q A).avg z / (res S p A).avg z

theorem shifted_side (t : Trio U I J C) (G : Gas κ Ω) (d e : κ → Ω → ℝ)
    (A : κ → Ω) (p : κ → Law Ω) :
    (res (I ∪ C) p A).avg (G.pure U (d+e)) =
    Real.exp (-(∑ i ∈ J, e i (A i))) *
      (res (I ∪ C) p A).avg (fun B => G.sea U I J d B *
        Real.exp (-G.removal I J C (I ∪ C) e B)) := by
  rw [← Law.smul]
  apply res_congr
  intro B hB
  rw [← restored t,partial_removal t,neg_add,Real.exp_add]
  have he : (∑ i ∈ J, e i (B i)) = ∑ i ∈ J, e i (A i) :=
    sum_congr rfl fun i hi => by rw [hB i (disjoint_left.mp t.side_disjoint.symm hi)]
  rw [he];ring

theorem Shield.ratio (a : G.Shield U I J C d e b p) (A : κ → Ω) (q : κ → Law Ω) :
    quotient (I ∪ C) q p (G.pure U (d+e)) A ≤
      Real.exp (expense U C b + 143/100*G.touch I J p A) *
        quotient (I ∪ C) q p (G.sea U I J d) A := by
  let z := fun B => G.sea U I J d B * Real.exp (-G.removal I J C (I ∪ C) e B)
  have hn (B) : 0 < z B := mul_pos (G.sea_pos _ _ _ _ _) (Real.exp_pos _)
  have he : (res (I ∪ C) q A).avg z ≤ (res (I ∪ C) q A).avg (G.sea U I J d) := by
    apply Law.mono
    intro B
    apply mul_le_of_le_one_right (G.sea_pos _ _ _ _ _).le
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (add_nonneg (add_nonneg (sum_nonneg fun i hi =>
        a.residual i ((union_subset a.trio.left a.trio.common) hi) _)
        (add_nonneg (G.internal_nn _ _) (G.cross_nn _ _ _))) (G.cross_nn _ _ _)))
  rw [quotient,shifted_side a.trio,shifted_side a.trio,
    mul_div_mul_left _ _ (Real.exp_pos _).ne',quotient,← mul_div_assoc,
    div_le_div_iff₀ ((res _ p A).pos hn) ((res _ p A).pos (G.sea_pos _ _ _ _))]
  exact (mul_le_mul he (a.side A) ((res _ p A).pos (G.sea_pos _ _ _ _)).le
    ((res _ q A).pos (G.sea_pos _ _ _ _)).le).trans_eq (by unfold z;ring)

end Gas

end

end BH

end

/-!
## Conditional second moment before integration over the endpoints
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

variable {G} {e : κ → Ω → ℝ} {b : κ → ℝ} {q : κ → Law Ω}

def friction (G : Gas κ Ω) (S : Finset κ) (p : κ → Law Ω) (j : κ) (x : Ω) :=
  ∑ i ∈ S, G.flow p i j x

omit [Fintype κ] in
theorem friction_nn (G : Gas κ Ω) (S : Finset κ) (p : κ → Law Ω) (j : κ) (x : Ω) :
    0 ≤ G.friction S p j x :=
  sum_nonneg fun _ _ => G.flow_nn _ _ _ _

omit [Fintype κ] in
theorem friction_total (G : Gas κ Ω) (I J : Finset κ) (p : κ → Law Ω) :
    (∑ j ∈ J, (p j).avg (G.friction I p j)) = G.bill I J p := by
  have he (j) : (p j).avg (G.friction I p j) =
      ∑ i ∈ I, (p i).avg fun a => (p j).avg (G.v i j a) := by
    unfold friction flow
    rw [Law.sum (p j) I (fun i b => (p i).avg (fun a => G.v i j a b))]
    exact sum_congr rfl fun i _ => (Law.swap _ _ (G.v i j)).symm
  simp_rw [he]
  exact sum_comm

omit [Fintype κ] in
theorem touch_total (G : Gas κ Ω) (I J : Finset κ) (p : κ → Law Ω) (A : κ → Ω) :
    G.touch I J p A = ∑ j ∈ J, G.friction I p j (A j) := sum_comm

def SparseRows (G : Gas κ Ω) (U : Finset κ) (p : κ → Law Ω) :=
  ∀ j ∈ U, ∀ x, G.friction U p j x ≤ 1/10000

omit [Fintype κ] in
theorem friction_le (hs : G.SparseRows U p) {S : Finset κ} (ht : S ⊆ U)
    {i : κ} (hi : i ∈ U) (x : Ω) :
    G.friction S p i x ≤ 1/10000 :=
  (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => G.flow_nn _ _ _ _)).trans (hs _ hi x)

omit [Fintype κ] in
theorem Shield.sparse (a : G.Shield U I J C d e b p) (i : κ) (hi : i ∈ I) :
    OneSiteBound p (G.sea U I J d) i (143/100) ∨ ∀ x, G.friction J p i x = 0 := by
  by_cases hd : (p i).avg (d i) ≤ 300/1000
  · exact Or.inl (a.on_set (a.trio.left hi) rfl hd)
  apply Or.inr
  intro x
  apply sum_eq_zero
  intro j hj
  have he := (a.flip.link j hj i hi).resolve_left (fun h => hd h.2)
  simp only [flow,he,Law.const]

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

variable {G} {e : κ → Ω → ℝ} {b : κ → ℝ} {q : κ → Law Ω}

theorem Shield.exponential (a : G.Shield U I J C d e b p) (hs : G.SparseRows U p) :
    (Law.pi p).avg (fun A => G.sea U I J d A *
      Real.exp (143/100*G.touch I J p A + 143/100*G.touch J I p A)) ≤
      (Law.pi p).avg (G.sea U I J d) * Real.exp (412/100*G.bill I J p) := by
  let v := fun (i : κ) (x : Ω) => 143/100 *
    G.friction (if i ∈ I then J else I) p i x
  have he (A : κ → Ω) : ∑ i ∈ I ∪ J, v i (A i) =
      143/100*G.touch I J p A + 143/100*G.touch J I p A := by
    rw [G.touch_total,G.touch_total J,sum_union a.trio.ij,mul_sum,mul_sum]
    rw [add_comm]
    exact congrArg₂ (·+·) (sum_congr rfl fun j hj => by simp [v,disjoint_left.mp a.trio.ij.symm hj])
      (sum_congr rfl fun i hi => by simp [v,hi])
  have ht : ∑ i ∈ I ∪ J, (p i).avg (v i) =
      143/100*G.bill I J p + 143/100*G.bill I J p := by
    rw [sum_union a.trio.ij]
    congr 1
    · rw [G.bill_flip,← G.friction_total,mul_sum]
      exact sum_congr rfl fun i hi => by simp [v,hi,Law.smul]
    rw [← G.friction_total,mul_sum]
    exact sum_congr rfl fun j hj => by
      simp [v,disjoint_left.mp a.trio.ij.symm hj,Law.smul]
  have hz (i : κ) (hi : i ∈ I ∪ J) (x) : v i x ≤ 1/1000 := by
    have ht : (if i ∈ I then J else I) ⊆ U := by
      split
      · exact a.trio.swap.left
      exact a.trio.left
    apply (mul_le_mul_of_nonneg_left (friction_le hs ht
      (union_subset a.trio.left a.trio.swap.left hi) x) (by norm_num : (0:ℝ)≤143/100)).trans
    norm_num
  have hu (i) (hi : i ∈ I ∪ J) :
      OneSiteBound p (G.sea U I J d) i (143/100) ∨ ∀ x, v i x = 0 := by
    rcases mem_union.mp hi with hi|hi
    · exact (a.sparse i hi).imp_right fun h x => by simp [v,hi,h]
    have h := a.flip.sparse i hi
    rw [G.sea_flip] at h
    exact h.imp_right fun h x => by simp [v,disjoint_left.mp a.trio.ij.symm hi,h]
  have h := OneSiteBound.fee (fun A => (G.sea_pos U I J d A).le)
    v (fun _ _ _ => mul_nonneg (by norm_num) (G.friction_nn _ _ _ _)) hz hu
  simp only [he,ht] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [G.bill_nn I J p])) ((Law.pi p).pos (G.sea_pos _ _ _ _)).le

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

variable {G} {e : κ → Ω → ℝ} {b : κ → ℝ} {q : κ → Law Ω}

def oneZ (d : κ → Ω → ℝ) (p : κ → Law Ω) (i : κ) :=
  (p i).avg (fun x => Real.exp (-d i x))

omit [Fintype κ] in
theorem oneZ_pos (d : κ → Ω → ℝ) (p : κ → Law Ω) (i : κ) : 0 < oneZ d p i :=
  (p i).pos fun _ => Real.exp_pos _

def change (G : Gas κ Ω) (I C : Finset κ) (d : κ → Ω → ℝ) (q p : κ → Law Ω) :=
  ((Law.pi q).avg (G.pure I d)*(∏ i ∈ C, oneZ d q i)) /
    ((Law.pi p).avg (G.pure I d)*(∏ i ∈ C, oneZ d p i))

theorem change_pos (G : Gas κ Ω) (I C : Finset κ) (d : κ → Ω → ℝ) (q p : κ → Law Ω) :
    0 < G.change I C d q p :=
  div_pos (mul_pos ((Law.pi q).pos (G.pure_pos _ _)) (prod_pos fun _ _ => oneZ_pos _ _ _))
    (mul_pos ((Law.pi p).pos (G.pure_pos _ _)) (prod_pos fun _ _ => oneZ_pos _ _ _))

theorem change_eq (t : Trio U I J C) (G : Gas κ Ω) (d : κ → Ω → ℝ)
    (q p : κ → Law Ω) (A : κ → Ω) :
    quotient (I ∪ C) q p (G.sea U I J d) A = G.change I C d q p := by
  rw [quotient,t.factor_res,t.factor_res,mul_right_comm _ (G.pure J d A),
    mul_right_comm ((Law.pi p).avg _) (G.pure J d A),
    mul_div_mul_right _ _ (G.pure_pos _ _ _).ne']
  rfl

theorem change_mul (t : Trio U I J C) (G : Gas κ Ω) (d : κ → Ω → ℝ)
    (q r p : κ → Law Ω) :
    G.change I C d q p * G.change J C d r p * (Law.pi p).avg (G.sea U I J d) =
      (Law.pi q).avg (G.pure I d) * (Law.pi r).avg (G.pure J d) *
        (∏ i ∈ C, oneZ d q i * oneZ d r i / oneZ d p i) := by
  have hi := (Law.pi p).pos (G.pure_pos I d)
  have hj := (Law.pi p).pos (G.pure_pos J d)
  have hc : 0 < ∏ i ∈ C, oneZ d p i := prod_pos fun _ _ => oneZ_pos _ _ _
  rw [t.factored_avg,change,change,prod_div_distrib,prod_mul_distrib]
  change _ * ((Law.pi p).avg (G.pure I d)*(Law.pi p).avg (G.pure J d)*
    (∏ i ∈ C, oneZ d p i)) = _
  field_simp

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

variable {G} {e : κ → Ω → ℝ} {b : κ → ℝ} {q : κ → Law Ω}

theorem quotient_pos (S : Finset κ) (q p : κ → Law Ω) {z : (κ → Ω) → ℝ}
    (hz : ∀ B, 0 < z B) (A : κ → Ω) : 0 < quotient S q p z A :=
  div_pos ((res _ _ _).pos hz) ((res _ _ _).pos hz)

theorem Shield.paired (a : G.Shield U I J C d e b p) (hs : G.SparseRows U p)
    (q r : κ → Law Ω) :
    (Law.pi p).avg (fun A => G.pure U (d+e) A *
      quotient (I ∪ C) q p (G.pure U (d+e)) A *
      quotient (J ∪ C) r p (G.pure U (d+e)) A) ≤
      Real.exp (2*expense U C b+412/100*G.bill I J p) *
        ((Law.pi q).avg (G.pure I d) * (Law.pi r).avg (G.pure J d) *
          (∏ i ∈ C, oneZ d q i * oneZ d r i / oneZ d p i)) := by
  let x := G.change I C d q p
  let y := G.change J C d r p
  let z := Real.exp (2*expense U C b)
  let z₀ := G.pure U (d+e)
  let v := G.sea U I J d
  let f := fun A => Real.exp (143/100*G.touch I J p A + 143/100*G.touch J I p A)
  have hh (A) :
      z₀ A * quotient (I ∪ C) q p z₀ A * quotient (J ∪ C) r p z₀ A ≤
      (z*x*y)*(v A*f A) := by
    have ha := a.ratio A q
    have hb := a.flip.ratio A r
    rw [change_eq a.trio] at ha
    rw [change_eq a.trio.swap] at hb
    apply (mul_le_mul (mul_le_mul (a.upper A) ha
      (quotient_pos _ _ _ (G.pure_pos _ _) _).le (G.sea_pos _ _ _ _ _).le) hb
      (quotient_pos _ _ _ (G.pure_pos _ _) _).le
      (mul_nonneg (G.sea_pos _ _ _ _ _).le
        (mul_nonneg (Real.exp_pos _).le (G.change_pos _ _ _ _ _).le))).trans_eq
    simp only [x,y,z,v,f,two_mul,Real.exp_add]
    ring
  apply ((Law.pi p).mono hh).trans
  rw [Law.smul,← change_mul a.trio]
  have ht : 0 ≤ z*x*y :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (G.change_pos _ _ _ _ _).le)
      (G.change_pos _ _ _ _ _).le
  apply (mul_le_mul_of_nonneg_left (a.exponential hs) ht).trans_eq
  rw [Real.exp_add]
  unfold x y z
  ring

end Gas

end

end BH

end

/-!
## Averaging bilinear fees with two distinguished endpoint laws
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

def sheet (I : Finset κ) (w : κ → Ω → ℝ) (A : κ → Ω) := ∏ i ∈ I, w i (A i)

omit [Fintype κ] [Fintype Ω] in
theorem sheet_local (I : Finset κ) (w : κ → Ω → ℝ) : Knows I (sheet I w) :=
  fun _ _ h => prod_congr rfl fun i hi => by rw [h i hi]

omit [Fintype κ] [Fintype Ω] in
theorem sheet_nn {I : Finset κ} {w : κ → Ω → ℝ} (hw : ∀ i ∈ I, ∀ x, 0 ≤ w i x)
    (A : κ → Ω) : 0 ≤ sheet I w A :=
  prod_nonneg fun i hi => hw i hi _

theorem sheet_mean (p : κ → Law Ω) (I : Finset κ) (w : κ → Ω → ℝ) :
    (Law.pi p).avg (sheet I w) = ∏ i ∈ I, (p i).avg (w i) := Law.pi_subprod p I w

structure Modest (I : Finset κ) (p : κ → Law Ω) (w : κ → Ω → ℝ) (u : κ) : Prop where
  nn : ∀ i ∈ I, ∀ a, 0 ≤ w i a
  total : ∀ i ∈ I, (p i).avg (w i) ≤ 1
  cap : ∀ i ∈ I, ∀ a, w i a ≤ 201/100 + if i = u then 9/10 else 0

omit [Fintype κ] in
theorem Modest.linear {I : Finset κ} {p : κ → Law Ω} {w : κ → Ω → ℝ} {u : κ}
    (a : Modest I p w u) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 9) {i : κ} (hi : i ∈ I)
    (v : Ω → ℝ) (hv : ∀ x, 0 ≤ v x) (hu : ∀ x, v x ≤ 1/10000) :
    (p i).avg (fun x => w i x * Real.exp (k*v x)) ≤
      Real.exp (202/100*k*(p i).avg v + if i = u then k/10000 else 0) := by
  let c := 201/100 + if i = u then (9/10:ℝ) else 0
  have ht := (p i).mono fun x => (mul_le_mul_of_nonneg_left (exp_increment
      (mul_nonneg hk (hv x)) (by linarith only [mul_le_mul hk' (hu x) (hv x) (by norm_num)]))
    (a.nn i hi x)).trans (show _ ≤ w i x + (c*(1001/1000)*k)*v x by
      linarith only [mul_le_mul_of_nonneg_right (show w i x ≤ c from a.cap i hi x)
        (mul_nonneg hk (hv x))])
  rw [Law.add,Law.smul] at ht
  apply ht.trans
  apply le_trans _ (Real.add_one_le_exp _)
  have h := mul_nonneg hk ((p i).nonneg hv)
  have hj := (p i).mono hu
  rw [Law.const] at hj
  unfold c
  split <;> linarith only [a.total i hi,h,mul_le_mul_of_nonneg_left hj hk,hk]

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Modest

variable {I J : Finset κ} {p : κ → Law Ω} {w : κ → Ω → ℝ} {u t : κ}

theorem sheet_exp (a : Modest I p w u) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 9)
    (v : κ → Ω → ℝ) (hv : ∀ i ∈ I, ∀ x, 0 ≤ v i x)
    (hu : ∀ i ∈ I, ∀ x, v i x ≤ 1/10000) :
    (Law.pi p).avg (fun A => sheet I w A * Real.exp (k*∑ i ∈ I, v i (A i))) ≤
      Real.exp (202/100*k*(∑ i ∈ I, (p i).avg (v i)) + k/10000) := by
  have hx (A) : sheet I w A * Real.exp (k*∑ i ∈ I, v i (A i)) =
      ∏ i ∈ I, (fun i x => w i x*Real.exp (k*v i x)) i (A i) := by
    rw [sheet,mul_sum,Real.exp_sum,prod_mul_distrib]
  simp_rw [hx]
  rw [Law.pi_subprod p I (fun i x => w i x*Real.exp (k*v i x))]
  apply (prod_le_prod₀ (fun i hi => (p i).nonneg fun x =>
    mul_nonneg (a.nn i hi x) (Real.exp_pos _).le)
    (fun i hi => a.linear hk hk' hi (v i) (hv i hi) (hu i hi))).trans
  rw [← Real.exp_sum,sum_add_distrib,← mul_sum,Real.exp_le_exp]
  simp only [sum_ite_eq']
  split
  · exact le_rfl
  exact add_le_add le_rfl (by positivity)

theorem double (a : Modest I p w u) (b : Modest J p w t)
    (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 42/10)
    (v : κ → κ → Ω → Ω → ℝ) (hv : ∀ i ∈ I, ∀ j ∈ J, ∀ x y, 0 ≤ v i j x y)
    (hl : ∀ A : κ → Ω, ∀ i ∈ I, ∀ x, ∑ j ∈ J, v i j x (A j) ≤ 1/10000)
    (hr : ∀ A : κ → Ω, ∀ j ∈ J, ∀ x, ∑ i ∈ I, v i j (A i) x ≤ 1/10000) :
    (Law.pi p).avg (fun B => (Law.pi p).avg (fun A => sheet I w A * sheet J w B *
      Real.exp (k*(∑ i ∈ I, ∑ j ∈ J, v i j (A i) (B j))))) ≤
    Real.exp (202/100*(202/100*k)*
      (∑ i ∈ I, ∑ j ∈ J, (p i).avg fun x => (p j).avg (v i j x)) +
        202/100*k/10000 + k/10000) := by
  let f := fun j x => ∑ i ∈ I, (p i).avg (fun y => v i j y x)
  have hf (j) (hj : j ∈ J) (x) : f j x ≤ 1/10000 := by
    have he := (Law.pi p).mono fun A => hr A j hj x
    rw [Law.const,Law.sum (Law.pi p) I (fun i A => v i j (A i) x)] at he
    simp_rw [fun i => Law.pi_one p i (fun y => v i j y x)] at he
    exact he
  have hf' (j) (hj : j ∈ J) (x) : 0 ≤ f j x :=
    sum_nonneg fun i hi => (p i).nonneg fun _ => hv i hi j hj _ _
  have he (B : κ → Ω) : (∑ i ∈ I, (p i).avg (fun x => ∑ j ∈ J, v i j x (B j))) =
      ∑ j ∈ J, f j (B j) := by
    simp only [f,Law.sum _ J (fun j x => v _ j x (B j))]
    rw [sum_comm]
  have ht : (∑ j ∈ J, (p j).avg (f j)) =
      ∑ i ∈ I, ∑ j ∈ J, (p i).avg fun x => (p j).avg (v i j x) := by
    rw [sum_comm (s := I)]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [Law.sum _ I (fun i x => (p i).avg fun y => v i j y x)]
    exact sum_congr rfl fun i _ => (Law.swap _ _ (v i j)).symm
  rw [← ht,Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (b.sheet_exp (show 0 ≤ 202/100*k by positivity) (by linarith only [hk']) f hf' hf)
    (Real.exp_pos _).le)
  rw [← Law.mul]
  apply Law.mono
  intro B
  have hv' := a.sheet_exp hk (by linarith only [hk'])
    (fun i x => ∑ j ∈ J, v i j x (B j))
    (fun i hi x => sum_nonneg fun j hj => hv i hi j hj x _) (hl B)
  rw [he,Real.exp_add] at hv'
  simp only [mul_right_comm _ (sheet J w B),Law.mul]
  exact (mul_le_mul_of_nonneg_right hv' (sheet_nn b.nn B)).trans_eq (by ring)

end Modest

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

variable {U I J C : Finset κ} {p : κ → Law Ω} {w : κ → Ω → ℝ} {u t : κ}

def pairedSum (I J : Finset κ) (v : κ → κ → Ω → Ω → ℝ) (A B : κ → Ω) :=
  ∑ i ∈ I, ∑ j ∈ J, v i j (A i) (B j)

omit [Fintype κ] [Fintype Ω] in
theorem pairedSum_local (I J : Finset κ) (v : κ → κ → Ω → Ω → ℝ) :
    Knows (I ∪ J) (fun A => pairedSum I J v A A) := by
  intro A B he
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    by rw [he i (mem_union_left _ hi),he j (mem_union_right _ hj)]

omit [Fintype κ] [Fintype Ω] in
theorem sheet_union {I J : Finset κ} (h : Disjoint I J) (w : κ → Ω → ℝ) (A : κ → Ω) :
    sheet (I ∪ J) w A = sheet I w A*sheet J w A := prod_union h

theorem sheet_separate (a : Trio U I J C)
    (v : κ → κ → Ω → Ω → ℝ) (k : ℝ) :
    (Law.pi p).avg (fun A => sheet U w A * Real.exp (k*pairedSum I J v A A)) =
      (∏ i ∈ C, (p i).avg (w i)) *
      (Law.pi p).avg (fun B => (Law.pi p).avg (fun A => sheet I w A * sheet J w B *
        Real.exp (k*pairedSum I J v A B))) := by
  let f := fun A => sheet (I ∪ J) w A * Real.exp (k*pairedSum I J v A A)
  have hf : Knows (I ∪ J) f := by
    intro A B h
    unfold f
    rw [sheet_local _ w A B h,show pairedSum I J v A A = _ from pairedSum_local _ _ v A B h]
  have he (A) : sheet U w A * Real.exp (k*pairedSum I J v A A) = sheet C w A*f A := by
    rw [a.parts,sheet_union a.end_disjoint,mul_comm _ (sheet C w A),mul_assoc]
  simp_rw [he]
  rw [Law.pi_indep _ a.end_disjoint.symm (sheet_local _ _) hf,sheet_mean,
    ← Law.pi_refresh p I f,Law.swap _ _ (fun A B => f (patch I A B))]
  have hx (A B) : f (patch I A B) = sheet I w A * sheet J w B *
      Real.exp (k*pairedSum I J v A B) := by
    unfold f
    have hh : sheet J w (patch I A B) = sheet J w B :=
      sheet_local _ w _ _ fun _ hj => patch_no (disjoint_left.mp a.ij.symm hj) _ _
    have ht : pairedSum I J v (patch I A B) (patch I A B) = pairedSum I J v A B :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
        by rw [patch_yes hi,patch_no (disjoint_left.mp a.ij.symm hj)]
    rw [sheet_union a.ij,(sheet_local I w).patch_eq,hh,ht]
  simp only [hx]

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

variable {U I J C : Finset κ} {p : κ → Law Ω} {w : κ → Ω → ℝ} {u t : κ}

theorem Trio.bilinear (a : Trio U I J C) (hu : Modest I p w u) (ht : Modest J p w t)
    (hc : ∀ i ∈ C, ∀ x, 0 ≤ w i x)
    (v : κ → κ → Ω → Ω → ℝ) (hv : ∀ i ∈ I, ∀ j ∈ J, ∀ x y, 0 ≤ v i j x y)
    (hl : ∀ A : κ → Ω, ∀ i ∈ I, ∀ x, ∑ j ∈ J, v i j x (A j) ≤ 1/10000)
    (hr : ∀ A : κ → Ω, ∀ j ∈ J, ∀ x, ∑ i ∈ I, v i j (A i) x ≤ 1/10000) :
    (Law.pi p).avg (fun A => sheet U w A * Real.exp (412/100*pairedSum I J v A A)) ≤
    (∏ i ∈ C, (p i).avg (w i)) * Real.exp (17*
      (∑ i ∈ I, ∑ j ∈ J, (p i).avg fun x => (p j).avg (v i j x)) + 13/10000) := by
  rw [sheet_separate a]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i hi => (p i).nonneg (hc i hi))
  apply (hu.double ht _ (by norm_num) (by norm_num) v hv hl hr).trans
  have hn : 0 ≤ ∑ i ∈ I, ∑ j ∈ J, (p i).avg fun x => (p j).avg (v i j x) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      Law.nonneg _ fun x => Law.nonneg _ (hv i hi j hj x)
  apply Real.exp_le_exp.mpr
  linarith only [hn]

end

end BH

end

/-!
## Distinguished particles and the common-label second moment
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {Ω : Type} [Fintype Ω]

def unitMean (p : Law Ω) (v : Ω → ℝ) (x : Ω) := v x / p.avg v

structure Windowed (v : Ω → ℝ) : Prop where
  lower : ∀ x, 100/135 ≤ v x
  upper : ∀ x, v x ≤ 1

namespace Windowed

variable {v : Ω → ℝ} (h : Windowed v) (p : Law Ω)

omit [Fintype Ω] in
theorem pos (h : Windowed v) (x : Ω) : 0 < v x :=
  lt_of_lt_of_le (by norm_num) (h.lower _)

include h in
theorem mean : p.avg (unitMean p v) = 1 := by
  simp only [Law.avg,unitMean,div_mul_eq_mul_div,← sum_div]
  exact div_self (p.pos h.pos).ne'

include h in
theorem bounds (x : Ω) : 100/135 ≤ unitMean p v x ∧ unitMean p v x ≤ 135/100 := by
  have hl := p.mono h.lower
  have hu := p.mono h.upper
  rw [p.const] at hl hu
  rw [unitMean,le_div_iff₀ (p.pos h.pos),div_le_iff₀ (p.pos h.pos)]
  constructor <;> linarith only [hl,hu,h.upper x,h.lower x]

include h in
theorem unit_pos (x : Ω) : 0 < unitMean p v x := div_pos (h.pos x) (p.pos h.pos)

include h in
theorem inv : p.avg (fun x => (unitMean p v x)⁻¹) ≤ 1023/1000 := by
  have he (x : Ω) : 1/v x ≤ 235/100-135/100*v x := by
    rw [div_le_iff₀ (h.pos x)]
    nlinarith only [h.lower x,h.upper x]
  have ht := p.mono he
  rw [Law.sub,Law.const,Law.smul] at ht
  simp only [unitMean,inv_div]
  simp only [div_eq_mul_inv,Law.smul] at ht ⊢
  linarith only [mul_le_mul_of_nonneg_left ht (p.pos h.pos).le,sq_nonneg (270*p.avg v-235)]

include h in
theorem square : p.avg (fun x => (unitMean p v x)^2) ≤ 1023/1000 := by
  have ht := p.mono (k := fun x => 235/135*v x - 100/135)
    (f := fun x => (v x)^2) fun x => by nlinarith only [h.lower x,h.upper x]
  rw [Law.sub,Law.const,Law.smul] at ht
  have hh : p.avg (fun x => (unitMean p v x)^2) = p.avg (fun x => (v x)^2)/(p.avg v)^2 := by
    simp only [unitMean,div_pow,Law.avg,div_mul_eq_mul_div,← sum_div]
  rw [hh,div_le_iff₀ (pow_pos (p.pos h.pos) 2)]
  linarith only [ht,sq_nonneg (1023/1000*p.avg v-235/270)]

end Windowed

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

structure Permit (p : κ → Law Ω) (S : Finset κ) (b i : κ) (r : κ → Ω → ℝ) : Prop where
  marked : b ∈ S
  index : i ∈ S
  diff : i ≠ b
  nn : ∀ j x, 0 ≤ r j x
  off : ∀ j, (j ∉ S ∨ j = b) → ∀ x, r j x = 1
  cap : ∀ j x, r j x ≤ 201/100
  mean : ∀ j, (p j).avg (r j) = 1
  pass : ∀ f : Ω → ℝ, (p i).avg (fun x => r i x*f x) = (p b).avg f

def liftAt (v : Ω → ℝ) (i j : κ) (x : Ω) := if j = i then v x else 1

def carriers (C : Finset κ) (b i j : κ) (r s w : κ → Ω → ℝ) (l : κ) (x : Ω) :=
  r l x * s l x * (liftAt (w b) i l x * liftAt (w b) j l x) *
    if l ∈ C then (w l x)⁻¹ else 1

variable {I J C U : Finset κ} {p : κ → Law Ω} {b i j : κ} {r s w : κ → Ω → ℝ}

omit [Fintype κ] [Fintype Ω] in
theorem carriers_swap (C : Finset κ) (b i j : κ) (r s w : κ → Ω → ℝ) :
    carriers C b i j r s w = carriers C b j i s r w := by
  ext;unfold carriers;ring

omit [Fintype κ] in
theorem Permit.carriers_nn (a : Permit p (I ∪ C) b i r) (d : Permit p (J ∪ C) b j s)
    (h : b ∈ C) (hw : ∀ l ∈ C, ∀ x, 0 < w l x)
    (l : κ) (x : Ω) : 0 ≤ carriers C b i j r s w l x := by
  have hp (u) : 0 ≤ liftAt (w b) u l x := ite_nonneg (hw _ h _).le zero_le_one
  refine mul_nonneg (mul_nonneg (mul_nonneg (a.nn _ _) (d.nn _ _))
    (mul_nonneg (hp _) (hp _))) ?_
  split
  next hl => exact inv_nonneg.mpr (hw _ hl _).le
  exact zero_le_one

omit [Fintype κ] in
theorem Permit.single (_a : Permit p (I ∪ C) b i r) (d : Permit p (J ∪ C) b j s)
    (t : Trio U I J C) {l : κ} (hl : l ∈ I) (x : Ω) :
    carriers C b i j r s w l x = r l x * liftAt (w b) i l x := by
  have he : l ∉ J ∪ C := disjoint_left.mp (disjoint_union_right.mpr ⟨t.ij,t.ic⟩) hl
  have hn : l ≠ j := ne_of_mem_of_not_mem d.index he |>.symm
  simp [carriers,d.off l (Or.inl he),liftAt,hn,disjoint_left.mp t.ic hl]

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

variable {I J C U : Finset κ} {p : κ → Law Ω} {b i j : κ} {r s w : κ → Ω → ℝ}

structure Centered (p : κ → Law Ω) (C : Finset κ) (w : κ → Ω → ℝ) : Prop where
  lo : ∀ l ∈ C, ∀ x, 100/135 ≤ w l x
  hi : ∀ l ∈ C, ∀ x, w l x ≤ 135/100
  mean : ∀ l ∈ C, (p l).avg (w l) = 1
  inv : ∀ l ∈ C, (p l).avg (fun x => (w l x)⁻¹) ≤ 1023/1000
  sq : ∀ l ∈ C, (p l).avg (fun x => (w l x)^2) ≤ 1023/1000

omit [Fintype κ] in
theorem Centered.pos (h : Centered p C w) (l : κ) (hl : l ∈ C) (x : Ω) : 0 < w l x :=
  lt_of_lt_of_le (by norm_num) (h.lo _ hl _)

omit [Fintype κ] in
theorem Permit.lift_mean {S : Finset κ} (a : Permit p S b i r)
    (h : b ∈ C) (hw : Centered p C w) (l : κ) :
    (p l).avg (fun x => r l x * liftAt (w b) i l x) = 1 := by
  by_cases hi : l=i
  · subst l
    simp only [liftAt,ite_true,a.pass,hw.mean b h]
  simp only [liftAt,ite_eq_right hi,mul_one,a.mean]

omit [Fintype κ] in
theorem Permit.modest (a : Permit p (I ∪ C) b i r) (d : Permit p (J ∪ C) b j s)
    (t : Trio U I J C) (h : b ∈ C) (hw : Centered p C w) :
    Modest I p (carriers C b i j r s w) i where
  nn l _ := a.carriers_nn d h hw.pos l
  total l hl := by
    rw [show carriers C b i j r s w l = _ from funext (a.single (w := w) d t hl),a.lift_mean h hw]
  cap l hl x := by
    rw [a.single d t hl,liftAt]
    split
    next => exact (mul_le_mul (a.cap _ _) (hw.hi _ h _) (hw.pos _ h _).le (by norm_num)).trans (by norm_num)
    next => simpa using a.cap l x

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

variable {I J C U : Finset κ} {p : κ → Law Ω} {b i j : κ} {r s w : κ → Ω → ℝ}

omit [Fintype κ] in
theorem Permit.shared (a : Permit p (I ∪ C) b i r) (d : Permit p (J ∪ C) b j s)
    (h : b ∈ C) (hw : Centered p C w) (l : κ) (hl : l ∈ C) :
    (p l).avg (carriers C b i j r s w l) ≤ 297/100 := by
  have he (x) : carriers C b i j r s w l x ≤
      135/100*(r l x*s l x*(liftAt (w b) i l x*liftAt (w b) j l x)) := by
    rw [carriers,ite_eq_left hl,mul_comm _ (w l x)⁻¹]
    have hp (k) : 0 ≤ liftAt (w b) k l x := ite_nonneg (hw.pos _ h _).le zero_le_one
    exact mul_le_mul_of_nonneg_right (by
      rw [← one_div,div_le_iff₀ (hw.pos l hl x)]
      linarith only [hw.lo l hl x]) (mul_nonneg
        (mul_nonneg (a.nn _ _) (d.nn _ _)) (mul_nonneg (hp _) (hp _)))
  apply ((p l).mono he).trans
  rw [Law.smul]
  have hlift (k) (x) : 0 ≤ liftAt (w b) k l x := ite_nonneg (hw.pos _ h _).le zero_le_one
  by_cases hi : l=i
  · by_cases hj : l=j
    · subst l
      subst j
      simp only [liftAt,ite_true,← sq]
      have hp := (p i).mono fun x =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (d.cap i x) (a.nn i x))
          (sq_nonneg (w b x))
      simp only [mul_right_comm _ (201/100:ℝ),Law.mul,a.pass] at hp
      linarith only [hp,hw.sq b h]
    have hp := (p l).mono fun x =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (d.cap l x) (a.nn l x))
        (hlift i x)
    simp only [mul_right_comm _ (201/100:ℝ),Law.mul,a.lift_mean h hw] at hp
    simp only [show ∀ x, liftAt (w b) j l x = 1 from fun _ => ite_eq_right hj,mul_one]
    linarith only [hp]
  have hp := (p l).mono fun x =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (a.cap l x) (d.nn l x))
      (hlift j x)
  simp only [mul_assoc (201/100:ℝ),Law.smul,d.lift_mean h hw] at hp
  simp only [show ∀ x, liftAt (w b) i l x = 1 from fun _ => ite_eq_right hi,one_mul]
  linarith only [hp]

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

variable {I J C U : Finset κ} {p : κ → Law Ω} {b i j : κ} {r s w : κ → Ω → ℝ}

omit [Fintype κ] in
theorem Permit.hits (a : Permit p (I ∪ C) b i r) (d : Permit p (J ∪ C) b j s)
    (h : b ∈ C) (hw : Centered p C w) :
    (∏ l ∈ C, (p l).avg (carriers C b i j r s w l)) ≤
      (297/100)^(C.erase b).card * (1023/1000) := by
  rw [← prod_erase_mul _ _ h]
  apply mul_le_mul _ _ ((p b).nonneg (a.carriers_nn d h hw.pos b)) (by positivity)
  · rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Law.nonneg _ (a.carriers_nn d h hw.pos _))
      fun l hl => a.shared d h hw l (mem_erase.mp hl).2
  have he : carriers C b i j r s w b = fun x => (w b x)⁻¹ := by
    ext x
    simp [carriers,liftAt,h,a.diff.symm,d.diff.symm,a.off b (Or.inr rfl),d.off b (Or.inr rfl)]
  rw [he]
  exact hw.inv b h

theorem Permit.payment (a : Permit p (I ∪ C) b i r) (d : Permit p (J ∪ C) b j s)
    (t : Trio U I J C) (h : b ∈ C) (hw : Centered p C w)
    (v : κ → κ → Ω → Ω → ℝ) (hv : ∀ i ∈ I, ∀ j ∈ J, ∀ x y, 0 ≤ v i j x y)
    (hl : ∀ A : κ → Ω, ∀ i ∈ I, ∀ x, ∑ j ∈ J, v i j x (A j) ≤ 1/10000)
    (hr : ∀ A : κ → Ω, ∀ j ∈ J, ∀ x, ∑ i ∈ I, v i j (A i) x ≤ 1/10000) :
    (Law.pi p).avg (fun A => sheet U (carriers C b i j r s w) A *
      Real.exp (412/100*pairedSum I J v A A)) ≤
    (297/100)^(C.erase b).card * (1023/1000) * Real.exp (17*
      (∑ i ∈ I, ∑ j ∈ J, (p i).avg fun x => (p j).avg (v i j x)) + 13/10000) := by
  have h₁ := a.modest d t h hw
  have h₂ := d.modest a t.swap h hw
  rw [carriers_swap] at h₂
  exact (t.bilinear h₁ h₂ (fun _ _ => a.carriers_nn d h hw.pos _) v hv hl hr).trans
    (mul_le_mul_of_nonneg_right (a.hits d h hw) (Real.exp_pos _).le)

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

variable {I J C U : Finset κ} {p : κ → Law Ω} {b i j : κ} {r s w : κ → Ω → ℝ}

omit [Fintype κ] [Fintype Ω] in
theorem lift_prod {U : Finset κ} {i : κ} (hi : i ∈ U) (f : Ω → ℝ) (A : κ → Ω) :
    (∏ j ∈ U, liftAt f i j (A j)) = f (A i) := by
  simp [liftAt,hi]

omit [Fintype κ] [Fintype Ω] in
theorem carriers_prod (hc : C ⊆ U) (hi : i ∈ U) (hj : j ∈ U)
    (A : κ → Ω) (b : κ) (r s w : κ → Ω → ℝ) :
    sheet U (carriers C b i j r s w) A = sheet U r A * sheet U s A *
      (w b (A i) * w b (A j)) * ∏ l ∈ C, (w l (A l))⁻¹ := by
  have he : (∏ l ∈ U, if l ∈ C then (w l (A l))⁻¹ else 1) =
      ∏ l ∈ C, (w l (A l))⁻¹ := by
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hc]
  simp only [sheet,carriers,prod_mul_distrib,lift_prod hi,lift_prod hj,he]

omit [Fintype κ] in
theorem Permit.sheet (a : Permit p (I ∪ C) b i r) (t : Trio U I J C) (A : κ → Ω) :
    sheet U r A = sheet (I ∪ C) r A := by
  apply Eq.symm
  apply prod_subset (union_subset t.left t.common)
  exact fun l _ hl => a.off l (Or.inl hl) _

end

end BH

end

/-!
## Conditional comparison on a union of resampled path families
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

structure Port (κ Ω T : Type) [Fintype Ω] [Fintype T] where
  law : κ → Law T
  fly : κ → T → Law Ω
  read : κ → Ω → T
  recovery : ∀ i x, 0 < (law i).pm x → ∀ a, 0 < (fly i x).pm a → read i a = x

namespace Port

variable (P : Port κ Ω T)

def sample (Y : κ → T) (i : κ) := P.fly i (Y i)

def prior (i : κ) := (P.law i).mix (P.fly i)

def scan (A : κ → Ω) := fun i => P.read i (A i)

def fixed (b : κ) (x : T) := Function.update P.prior b (P.fly b x)

def z (d : κ → Ω → ℝ) (i : κ) (x : T) :=
  (P.fly i x).avg (fun a => Real.exp (-d i a))

def balanced (d : κ → Ω → ℝ) (i : κ) := unitMean (P.law i) (P.z d i)

omit [Fintype κ] in
theorem z_avg (d : κ → Ω → ℝ) (i : κ) :
    (P.law i).avg (P.z d i) = Gas.oneZ d P.prior i :=
  (Law.mix_avg _ _ _).symm

omit [Fintype κ] in
theorem balanced_eq (d : κ → Ω → ℝ) (Y : κ → T) (i : κ) :
    P.balanced d i (Y i) = Gas.oneZ d (P.sample Y) i / Gas.oneZ d P.prior i := by
  rw [balanced,unitMean,P.z_avg]
  rfl

omit [Fintype κ] in
theorem fixed_eq (b : κ) (x : T) :
    P.fixed b x b = P.fly b x := Function.update_self _ _ _

omit [Fintype κ] in
theorem fixed_other {b i : κ} (h : i ≠ b) (x : T) :
    P.fixed b x i = P.prior i := Function.update_of_ne h _ _

theorem pi_inner {p : κ → Law Ω} {A : κ → Ω} (ha : 0 < (Law.pi p).pm A) (i : κ) :
    0 < (p i).pm (A i) := by
  rcases ((p i).nn (A i)).eq_or_lt with h|h
  · have he : (Law.pi p).pm A = 0 := prod_eq_zero (mem_univ i) h.symm
    exact (ne_of_lt ha he.symm).elim
  exact h

theorem lift (f : (κ → T) → (κ → Ω) → ℝ) :
    (Law.pi P.prior).avg (fun A => f (P.scan A) A) =
      (Law.pi P.law).avg (fun Y => (Law.pi (P.sample Y)).avg (f Y)) := by
  unfold prior
  rw [Law.pi_mix]
  apply Law.congr
  intro Y hY
  apply Law.congr
  intro A hA
  have he : P.scan A = Y :=
    funext fun i => P.recovery _ _ (pi_inner hY i) _ (pi_inner hA i)
  rw [he]

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

def rate (P : Port κ Ω T) (G : Gas κ Ω) (i j : κ) (x y : T) :=
  (P.fly i x).avg fun a => (P.fly j y).avg (G.v i j a)

omit [Fintype κ] in
theorem rate_nn (P : Port κ Ω T) (G : Gas κ Ω) (i j : κ) (x y : T) :
    0 ≤ P.rate G i j x y :=
  Law.nonneg _ fun _ => Law.nonneg _ fun _ => G.nn _ _ _ _

omit [Fintype κ] in
theorem rate_swap (P : Port κ Ω T) (G : Gas κ Ω) (i j : κ) (x y : T) :
    P.rate G i j x y = P.rate G j i y x := by
  unfold rate
  rw [Law.swap]
  exact congrArg _ (funext fun a => congrArg _ (funext fun c => G.flip _ _ _ _))

omit [Fintype κ] in
theorem rate_avg (P : Port κ Ω T) (G : Gas κ Ω) (I J : Finset κ) :
    (∑ i ∈ I, ∑ j ∈ J, (P.law i).avg fun x => (P.law j).avg (P.rate G i j x)) =
      G.bill I J P.prior := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold prior
  simp only [Law.mix_avg]
  apply congrArg
  ext x
  exact ((P.fly i x).swap (P.law j) (fun a y => (P.fly j y).avg (G.v i j a))).symm

omit [Fintype κ] in
theorem rate_bound (hs : ∀ Y, G.SparseRows U (P.sample Y)) (hj : J ⊆ U)
    (Y : κ → T) (i : κ) (hi : i ∈ U) (x : T) :
    ∑ j ∈ J, P.rate G i j x (Y j) ≤ 1/10000 := by
  have he (j) : P.rate G i j x (Y j) =
      (P.fly i x).avg (G.flow (P.sample Y) j i) := by
    rw [P.rate_swap]
    exact Law.swap _ _ _
  simp_rw [he]
  rw [← Law.sum _ J (fun j a => G.flow (P.sample Y) j i a)]
  exact ((P.fly i x).mono (fun a => Gas.friction_le (hs Y) hj hi a)).trans_eq (Law.const _ _)

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

omit [Fintype κ] in
theorem z_bounds (a : ∀ Y, G.Shield U I J C d e m (P.sample Y)) {l : κ}
    (hl : l ∈ C) : Windowed (P.z d l) := by
  constructor
  · intro x
    have ht := a (fun _ => x)
    have hs : (P.fly l x).avg (d l) ≤ 300/1000 := (ht.held l hl).trans (by norm_num)
    have he := (P.fly l x).jensen_fee (fun _ => 1) (fun _ => zero_lt_one)
      (d l) (c := 300/1000) (by simpa [Law.const] using hs)
    simp only [Law.const,one_mul] at he
    change 100/135 ≤ (P.fly l x).avg (fun a => Real.exp (-d l a))
    have hq : Real.exp (300/1000) ≤ 135/100 := by
      apply le_trans (le_highExp 0 (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num) (by norm_num))
      norm_num [highExp,lowExp]
    linarith only [he,mul_le_mul_of_nonneg_right hq
      ((P.fly l x).nonneg fun a => (Real.exp_pos (-d l a)).le)]
  intro x
  have ht := a (fun _ => x)
  exact ((P.fly l x).mono fun a => Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (ht.nn l (ht.trio.common hl) a))).trans_eq (Law.const _ _)

omit [Fintype κ] in
theorem centered (a : ∀ Y, G.Shield U I J C d e m (P.sample Y)) :
    Centered P.law C (P.balanced d) where
  lo _ hl x := ((z_bounds a hl).bounds _ x).1
  hi _ hl x := ((z_bounds a hl).bounds _ x).2
  mean _ hl := (z_bounds a hl).mean _
  inv _ hl := (z_bounds a hl).inv _
  sq _ hl := (z_bounds a hl).square _

omit [Fintype κ] in
theorem fixed_prod (P : Port κ Ω T) (d : κ → Ω → ℝ) (h : b ∈ C) (x : T) :
    (∏ l ∈ C, Gas.oneZ d (P.fixed b x) l) =
      (∏ l ∈ C, Gas.oneZ d P.prior l) * P.balanced d b x := by
  rw [← prod_erase_mul _ _ h,← prod_erase_mul (f := Gas.oneZ d P.prior) _ h]
  have he (l) (hl : l ∈ C.erase b) :
      Gas.oneZ d (P.fixed b x) l = Gas.oneZ d P.prior l := by
    rw [Gas.oneZ,P.fixed_other (mem_erase.mp hl).1];rfl
  rw [prod_congr rfl he,balanced,unitMean,P.z_avg,mul_assoc,
    mul_div_cancel₀ _ (Gas.oneZ_pos _ _ _).ne',show Gas.oneZ d (P.fixed b x) b = P.z d b x by rw [Gas.oneZ,P.fixed_eq];rfl]

theorem fixed_mean (P : Port κ Ω T) (G : Gas κ Ω) (d : κ → Ω → ℝ) (h : b ∉ I) (x : T) :
    (Law.pi (P.fixed b x)).avg (G.pure I d) = (Law.pi P.prior).avg (G.pure I d) :=
  Law.pi_local _ _ (G.pure_local I d) fun _ hi =>
    P.fixed_other (ne_of_mem_of_not_mem hi h) _

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

theorem split_cost (a : Permit P.law (I ∪ C) b i r) (a' : Permit P.law (J ∪ C) b j s)
    (t : Trio U I J C) (h : b ∈ C) (Y : κ → T) :
    sheet (I ∪ C) r Y * sheet (J ∪ C) s Y *
      ((Law.pi (P.fixed b (Y i))).avg (G.pure I d) *
        (Law.pi (P.fixed b (Y j))).avg (G.pure J d) *
        (∏ l ∈ C, Gas.oneZ d (P.fixed b (Y i)) l * Gas.oneZ d (P.fixed b (Y j)) l /
          Gas.oneZ d (P.sample Y) l)) =
      (Law.pi P.prior).avg (G.sea U I J d) *
        sheet U (carriers C b i j r s (P.balanced d)) Y := by
  have hi : i ∈ U := (union_subset t.left t.common) a.index
  have hj : j ∈ U := (union_subset t.swap.left t.common) a'.index
  rw [P.fixed_mean G d (disjoint_left.mp t.ic.symm h),
    P.fixed_mean G d (disjoint_left.mp t.jc.symm h),
    prod_div_distrib,prod_mul_distrib,P.fixed_prod d h,P.fixed_prod d h,
    carriers_prod t.common hi hj,a.sheet t,a'.sheet t.swap,t.factored_avg]
  have he : (∏ l ∈ C, (P.balanced d l (Y l))⁻¹) =
      (∏ l ∈ C, Gas.oneZ d P.prior l) / (∏ l ∈ C, Gas.oneZ d (P.sample Y) l) := by
    simp only [P.balanced_eq,inv_div,prod_div_distrib]
  rw [he]
  unfold Gas.oneZ
  ring

def ticket (P : Port κ Ω T) (S : Finset κ) (r : κ → T → ℝ) (b i : κ)
    (z : (κ → Ω) → ℝ) (Y : κ → T) (A : κ → Ω) :=
  sheet S r Y * Gas.quotient S (P.fixed b (Y i)) (P.sample Y) z A

def likelihood (P : Port κ Ω T) (S : Finset κ) (r : κ → T → ℝ) (b i : κ)
    (z : (κ → Ω) → ℝ) (A : κ → Ω) :=
  P.ticket S r b i z (P.scan A) A

theorem ticket_bound (a : Permit P.law (I ∪ C) b i r) (a' : Permit P.law (J ∪ C) b j s)
    (h : b ∈ C) (Y : κ → T) (ha : G.Shield U I J C d e m (P.sample Y))
    (hs : G.SparseRows U (P.sample Y)) :
    (Law.pi (P.sample Y)).avg (fun A => G.pure U (d+e) A *
      P.ticket (I ∪ C) r b i (G.pure U (d+e)) Y A *
      P.ticket (J ∪ C) s b j (G.pure U (d+e)) Y A) ≤
      (Real.exp (2*Gas.expense U C m)*(Law.pi P.prior).avg (G.sea U I J d)) *
      (sheet U (carriers C b i j r s (P.balanced d)) Y *
        Real.exp (412/100*pairedSum I J (P.rate G) Y Y)) := by
  have he := mul_le_mul_of_nonneg_left (ha.paired hs (P.fixed b (Y i)) (P.fixed b (Y j)))
    (mul_nonneg (sheet_nn (fun l _ => a.nn l) (I := I ∪ C) Y)
      (sheet_nn (fun l _ => a'.nn l) (I := J ∪ C) Y))
  rw [← Law.smul,mul_left_comm,split_cost a a' ha.trio h, Real.exp_add] at he
  apply le_trans _ (he.trans_eq ?_)
  · exact le_of_eq (congrArg _ (funext fun A => by unfold ticket; ring))
  change Real.exp _ * Real.exp (412/100 * pairedSum I J (P.rate G) Y Y) * _ = _
  ring

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

theorem ticket_constants {E M L : ℝ} (hM : 0 ≤ M) (k : ℕ)
    (hE : E = 143/100 * L + 15/10^5*((k:ℝ)+1)) :
    Real.exp (2*E)*Real.exp (E+(143/100)^2*M) *
      ((297/100)^k*(1023/1000)*Real.exp (17*M+13/10000)) ≤
    1025/1000 * (298/100)^k * Real.exp (429/100*L + 191/10*M) := by
  have he : Real.exp (45/10^5) ≤ 1001/1000 := by
    exact (exp_increment (by norm_num) (by norm_num : (45:ℝ)/10^5 ≤ 1/1000)).trans (by norm_num)
  have ht : Real.exp (175/10^5) ≤ 10019/10000 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hh : 2*E+(E+(143/100)^2*M)+(17*M+13/10000) ≤
      175/10^5 + k*(45/10^5) + (429/100*L+191/10*M) := by
    linarith only [hE,hM]
  rw [← Real.exp_add,← mul_assoc,mul_right_comm _ _ (Real.exp (17*M+13/10000)),
    ← Real.exp_add]
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (by positivity :
    0 ≤ (297/100:ℝ)^k*(1023/1000))).trans
  rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,
    show ∀ a b c d : ℝ, a*b*c*(d*(1023/1000)) = a*(1023/1000)*(b*d)*c from by intros;ring,
    ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul _ _ (by positivity) (by norm_num)
  · linarith only [ht]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [he]) k

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

theorem likelihood_second (a : Permit P.law (I ∪ C) b i r) (a' : Permit P.law (J ∪ C) b j s)
    (h : b ∈ C) (ha : ∀ Y, G.Shield U I J C d e m (P.sample Y))
    (hs : ∀ Y, G.SparseRows U (P.sample Y)) (hp : G.Shield U I J C d e m P.prior) :
    (Law.pi P.prior).avg (fun A => G.pure U (d+e) A *
      P.likelihood (I ∪ C) r b i (G.pure U (d+e)) A *
      P.likelihood (J ∪ C) s b j (G.pure U (d+e)) A) ≤
      (1025/1000 * (298/100)^(C.erase b).card *
        Real.exp (429/100*(∑ l ∈ U, m l)+191/10*G.bill I J P.prior)) *
        (Law.pi P.prior).avg (G.pure U (d+e)) := by
  have t := hp.trio
  have hh := a.payment a' t h (centered ha) (P.rate G)
    (fun l _ k _ => P.rate_nn G l k)
    (fun Y l hl => rate_bound hs t.swap.left Y l (t.left hl))
    (fun Y k hk x => by
      simp_rw [P.rate_swap G _ k _ x]
      exact rate_bound hs t.left Y k (t.swap.left hk) x)
  rw [P.rate_avg G] at hh
  have h₀ := (Law.pi P.law).mono fun Y => ticket_bound a a' h Y (ha Y) (hs Y)
  rw [← P.lift (fun Y A => G.pure U (d+e) A *
      P.ticket (I ∪ C) r b i (G.pure U (d+e)) Y A *
      P.ticket (J ∪ C) s b j (G.pure U (d+e)) Y A),Law.smul] at h₀
  have hz := (Law.pi P.prior).pos (G.pure_pos U (d+e))
  have he := ticket_constants (L := ∑ l ∈ U, m l) (E := Gas.expense U C m)
    (G.bill_nn I J P.prior) (C.erase b).card (by
      rw [Gas.expense,← Nat.cast_add_one,card_erase_add_one h])
  apply h₀.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right he hz.le)
  have hm := (Law.pi P.prior).pos (G.sea_pos U I J d)
  apply (mul_le_mul_of_nonneg_left hh (mul_nonneg (Real.exp_pos _).le hm.le)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.full (Real.exp_pos _).le)
    (by positivity)).trans_eq
  ring

end Port

end

end BH

end

/-!
## Boundary fields and the two-path estimate on the full product space
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

omit [Fintype κ] [Fintype Ω] in
theorem patch_in {S U : Finset κ} (hs : S ⊆ U) (A B Z : κ → Ω) :
    patch S Z (patch U B A) = patch U (patch S Z B) A := by
  ext i
  by_cases hi : i ∈ S
  · simp only [patch_yes hi,patch_yes (hs hi)]
  simp only [patch_no hi]
  by_cases h : i ∈ U <;> simp [patch,h,hi]

theorem res_change {S U : Finset κ} (hs : S ⊆ U) (A B : κ → Ω)
    (p q : κ → Law Ω) (hp : ∀ i ∈ S, p i = q i)
    (z f : (κ → Ω) → ℝ) (c : ℝ) (hz : ∀ B, z (patch U B A) = c * f B) :
    (res S p (patch U B A)).avg z = c*(res S q B).avg f := by
  rw [res_avg,res_avg,← Law.smul]
  simp_rw [patch_in hs,hz]
  apply Law.pi_local _ _ (I := S) _ hp
  intro X Y he
  have ht : patch S X B = patch S Y B := by
    ext i;by_cases h : i ∈ S <;> simp [patch,h,he]
  simp only [ht]

theorem Port.local_likelihood {S U : Finset κ} {P : Port κ Ω T} {r : κ → T → ℝ} {b i : κ}
    (hs : S ⊆ U) (a : Permit P.law S b i r) (A B : κ → Ω)
    {z f : (κ → Ω) → ℝ} {c : ℝ} (hc : 0 < c)
    (hz : ∀ B, z (patch U B A) = c*f B) :
    P.likelihood S r b i z (patch U B A) = P.likelihood S r b i f B := by
  have he : ∀ i ∈ S, P.scan (patch U B A) i = P.scan B i :=
    fun _ hi => congrArg _ (patch_yes (hs hi) _ _)
  rw [Port.likelihood,Port.ticket,Port.likelihood,Port.ticket,
    sheet_local S r _ _ he,he i a.index,Gas.quotient,Gas.quotient,
    res_change hs A B _ _ (fun _ _ => rfl) _ _ _ hz,res_change hs A B (P.sample (P.scan (patch U B A))) (P.sample (P.scan B))
      (fun j hj => congrArg (P.fly j) (he j hj)) _ _ _ hz,mul_div_mul_left _ _ hc.ne']

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

def outside (U : Finset κ) (A : κ → Ω) (i : κ) (x : Ω) :=
  ∑ j ∈ Uᶜ, G.v i j x (A j)

def weight (A : κ → Ω) := Real.exp (-G.internal univ A)

omit [Fintype Ω] in
theorem outside_nn (U : Finset κ) (A : κ → Ω) (i : κ) (x : Ω) :
    0 ≤ G.outside U A i x := sum_nonneg fun _ _ => G.nn _ _ _ _

omit [Fintype Ω] in
theorem outside_local (U : Finset κ) (i : κ) : Knows Uᶜ (fun A => G.outside U A i) := by
  intro A B he
  ext x
  exact sum_congr rfl fun j hj => by rw [he j hj]

omit [Fintype Ω] in
theorem weight_pos (A : κ → Ω) : 0 < G.weight A := Real.exp_pos _

omit [Fintype Ω] in
theorem weight_res (U : Finset κ) (A B : κ → Ω) :
    G.weight (patch U B A) = Real.exp (-G.internal Uᶜ A)*G.pure U (G.outside U A) B := by
  have he : G.internal univ (patch U B A) = G.internal U B + G.internal Uᶜ A +
      ∑ i ∈ U, G.outside U A i (B i) := by
    have hd : Disjoint U Uᶜ := disjoint_compl_right
    have ht := G.internal_union hd (patch U B A)
    rw [union_compl, (G.internal_local U).patch_eq,G.internal_local Uᶜ _ A
      (fun _ hi => patch_no (mem_compl.mp hi) _ _)] at ht
    rw [ht]
    congr 1
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      by rw [patch_yes hi,patch_no (mem_compl.mp hj)]
  rw [weight,he,pure,← Real.exp_add]
  congr 1
  ring

def damp (u : ℝ) := (300/1000)/(300/1000+u)

theorem damp_range {u : ℝ} (h : 0 ≤ u) :
    0 ≤ damp u ∧ damp u ≤ 1 := by
  unfold damp
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [h])⟩

def quietPart (active : κ → Prop) (m : κ → ℝ) (v : κ → Ω → ℝ) (i : κ) (x : Ω) :=
  (if active i then damp (m i) else 1)*v i x

def leftPart (active : κ → Prop) (m : κ → ℝ) (v : κ → Ω → ℝ) (i : κ) (x : Ω) :=
  (1-(if active i then damp (m i) else 1))*v i x

omit [Fintype κ] [Fintype Ω] in
theorem restoredPart (active : κ → Prop) (m : κ → ℝ) (v : κ → Ω → ℝ) :
    quietPart active m v + leftPart active m v = v := by
  ext
  simp only [Pi.add_apply,quietPart,leftPart]
  ring

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Gas

variable (G : Gas κ Ω) {U I J C : Finset κ} {d : κ → Ω → ℝ} {p : κ → Law Ω}

structure Ceiling (U : Finset κ) (c : κ → κ → ℝ) (p : κ → Law Ω) : Prop where
  row : ∀ i ∈ U, ∑ j ∈ U, c i j ≤ 1/10000
  col : ∀ i ∈ U, ∑ j ∈ U, c j i ≤ 1/10000
  dominance : ∀ i ∈ U, ∀ j ∈ U, ∀ a, G.flow p i j a ≤ c i j

structure Charged (U I J C : Finset κ) (B : κ → Prop) (m : κ → ℝ)
    (v : κ → Ω → ℝ) (p : κ → Law Ω) : Prop where
  trio : Trio U I J C
  active : ∀ i ∈ C, B i
  shared : ∀ i ∈ I, ∀ j ∈ J, B i ∧ B j ∨ ∀ a b, G.v i j a b = 0
  nn : ∀ i ∈ U, 0 ≤ m i
  within : ∀ i ∈ U, B i → (p i).avg (v i) ≤ 300/1000 + m i

variable {G} {B : κ → Prop} {v : κ → Ω → ℝ} {c : κ → κ → ℝ} {m : κ → ℝ}

omit [Fintype κ] in
theorem Ceiling.sparse (h : G.Ceiling U c p) : G.SparseRows U p :=
  fun j hj x => (sum_le_sum fun i hi => h.dominance i hi j hj x).trans (h.col _ hj)

omit [Fintype κ] in
theorem Ceiling.small (h : G.Ceiling U c p) {i : κ} (hi : i ∈ U) : G.Small U p i :=
  fun A => (sum_le_sum fun j hj => h.dominance i hi j hj (A j)).trans (h.row i hi)

omit [Fintype κ] in
theorem Charged.shield (a : G.Charged U I J C B m v p) (hs : G.Ceiling U c p)
    (hv : ∀ i x, 0 ≤ v i x) :
    G.Shield U I J C (quietPart B m v) (leftPart B m v) m p := by
  have he (i) (hi : i ∈ U) : 0 ≤ (if B i then damp (m i) else 1) ∧
      (if B i then damp (m i) else 1) ≤ 1 := by
    split
    · exact damp_range (a.nn _ hi)
    exact ⟨zero_le_one,le_rfl⟩
  have ha (i) (hi : i ∈ U) (hi' : B i) : (p i).avg (quietPart B m v i) ≤ 300/1000 := by
    unfold quietPart
    rw [ite_eq_left hi',Law.smul,damp,div_mul_eq_mul_div,div_le_iff₀
      (by linarith only [a.nn i hi])]
    linarith only [a.within i hi hi']
  refine ⟨a.trio,fun i hi x => mul_nonneg (he i hi).1 (hv _ _),
    fun i hi x => mul_nonneg (sub_nonneg.mpr (he i hi).2) (hv _ _),
    fun _ hi => hs.small hi,?_,fun i hi => ha i (a.trio.common hi) (a.active _ hi),?_,
    fun i hi j hj => (a.shared i hi j hj).imp_left fun hh =>
      ⟨ha _ (a.trio.left hi) hh.1,ha _ (a.trio.swap.left hj) hh.2⟩⟩
  · intro i hi
    unfold leftPart
    rw [Law.smul]
    by_cases hb : B i
    · rw [ite_eq_left hb]
      have ht := (damp_range (a.nn i hi)).2
      apply (mul_le_mul_of_nonneg_left (a.within i hi hb) (sub_nonneg.mpr ht)).trans
      have hd : 0 < 300/1000 + m i := by linarith only [a.nn i hi]
      rw [sub_mul,one_mul,damp,div_mul_cancel₀ _ hd.ne']
      exact le_of_eq (by ring)
    simp [hb,a.nn i hi]
  intro i hi
  by_cases hb : B i
  · exact Or.inl (ha _ hi hb)
  exact Or.inr fun x => by simp [leftPart,hb]

end Gas

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

variable {B : κ → Prop} {c : κ → κ → ℝ}

theorem base_ceiling (hc : ∀ Y, G.Ceiling U c (P.sample Y)) :
    G.Ceiling U c P.prior := by
  obtain ⟨Y,_⟩ := (Law.pi P.law).witness
  refine ⟨(hc Y).row,(hc Y).col,?_⟩
  intro i hi j hj y
  rw [Gas.flow,prior,Law.mix_avg]
  exact ((P.law i).mono fun x => (show (P.fly i x).avg (fun a => G.v i j a y) ≤ c i j from
    (hc (fun _ => x)).dominance _ hi _ hj y)).trans_eq (Law.const _ _)

theorem base_charged {v : κ → Ω → ℝ} (hc : ∀ Y, G.Charged U I J C B m v (P.sample Y)) :
    G.Charged U I J C B m v P.prior := by
  obtain ⟨Y,_⟩ := (Law.pi P.law).witness
  refine ⟨(hc Y).trio,(hc Y).active,(hc Y).shared,(hc Y).nn,?_⟩
  intro i hi hB
  rw [prior,Law.mix_avg]
  exact ((P.law i).mono fun x => (show (P.fly i x).avg (v i) ≤ 300/1000+m i from
    (hc (fun _ => x)).within i hi hB)).trans_eq (Law.const _ _)

def factor (G : Gas κ Ω) (P : Port κ Ω T) (I J C : Finset κ) (b : κ) (z : ℝ) :=
  1025/1000 * (298/100)^(C.erase b).card * Real.exp (429/100*z+191/10*G.bill I J P.prior)

theorem local_second (a : Permit P.law (I ∪ C) b i r) (a' : Permit P.law (J ∪ C) b j s)
    (h : b ∈ C) (hc : ∀ Y, G.Ceiling U c (P.sample Y))
    (A : κ → Ω) (hm : ∀ Y, G.Charged U I J C B m (G.outside U A) (P.sample Y)) :
    (res U P.prior A).avg (fun Z => G.weight Z *
      P.likelihood (I ∪ C) r b i G.weight Z *
      P.likelihood (J ∪ C) s b j G.weight Z) ≤
      factor G P I J C b (∑ i ∈ U, m i) * (res U P.prior A).avg G.weight := by
  have ha := (base_charged hm).shield (base_ceiling hc) (G.outside_nn U A)
  have he := likelihood_second a a' h
    (fun Y => (hm Y).shield (hc Y) (G.outside_nn U A)) (fun Y => (hc Y).sparse) ha
  rw [Gas.restoredPart] at he
  have ht := ha.trio
  rw [res_avg,res_avg]
  simp only [P.local_likelihood (union_subset ht.left ht.common) a A _ (Real.exp_pos _)
      (G.weight_res U A),
    P.local_likelihood (union_subset ht.swap.left ht.common) a' A _ (Real.exp_pos _)
      (G.weight_res U A),
    G.weight_res,mul_assoc (Real.exp _),Law.smul]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [mul_assoc,factor] using he

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

omit [Fintype κ] in
theorem price_mono (G : Gas κ Ω) (P : Port κ Ω T) (I J C : Finset κ) (b : κ) :
    Monotone (factor G P I J C b) := by
  intro v w hv
  unfold factor
  gcongr

theorem coupled (a : Permit P.law (I ∪ C) b i r) (a' : Permit P.law (J ∪ C) b j s)
    (h : b ∈ C) {c : κ → κ → ℝ}
    (hc : ∀ Y, G.Ceiling U c (P.sample Y))
    (fee : (κ → Ω) → ℝ)
    (hm : ∀ A, ∃ B m, (∀ Y, G.Charged U I J C B m (G.outside U A) (P.sample Y)) ∧
      ∀ Z, (∀ k ∉ U, Z k = A k) → (∑ l ∈ U, m l) ≤ fee Z) :
    (Law.pi P.prior).avg (fun Z => G.weight Z *
      P.likelihood (I ∪ C) r b i G.weight Z *
      P.likelihood (J ∪ C) s b j G.weight Z) ≤
      (Law.pi P.prior).avg (fun Z => factor G P I J C b (fee Z)*G.weight Z) := by
  rw [← res_fubini U P.prior,← res_fubini U P.prior
    (fun Z => factor G P I J C b (fee Z)*G.weight Z)]
  apply Law.mono
  intro A
  obtain ⟨B,m,hm,hm'⟩ := hm A
  apply (local_second a a' h hc A hm).trans
  rw [← Law.smul,res_avg,res_avg]
  apply Law.mono
  intro Z
  exact mul_le_mul_of_nonneg_right
    (price_mono _ _ _ _ _ _ (hm' _ fun _ hk => patch_no hk Z A)) (G.weight_pos _).le

theorem likelihood_nonneg (P : Port κ Ω T) {S : Finset κ} (a : Permit P.law S b i r)
    {z : (κ → Ω) → ℝ} (hz : ∀ A, 0 < z A) (A : κ → Ω) :
    0 ≤ P.likelihood S r b i z A :=
  mul_nonneg (sheet_nn (fun l _ => a.nn l) _) (Gas.quotient_pos _ _ _ hz _).le

end Port

end

end BH

end

/-!
## Exact endpoint replacement with a distinguished observation
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Permit

variable {p : κ → Law Ω} {S : Finset κ} {r : κ → Ω → ℝ} {i b : κ}

def aim (a : Permit p S b i r) (j : κ) : Law Ω where
  pm x := r j x * (p j).pm x
  nn _ := mul_nonneg (a.nn _ _) ((p j).nn _)
  mass := a.mean j

omit [Fintype κ] in
theorem aim_eq (a : Permit p S b i r) (j : κ) (f : Ω → ℝ) :
    (a.aim j).avg f = (p j).avg (fun x => r j x*f x) := by
  simp only [Law.avg,aim,mul_left_comm (r j _),mul_assoc]

omit [Fintype κ] in
theorem carry (a : Permit p S b i r) (f : Ω → ℝ) : (a.aim i).avg f = (p b).avg f := by
  rw [a.aim_eq,a.pass]

omit [Fintype κ] in
theorem own (a : Permit p S b i r) (f : Ω → ℝ) : (a.aim b).avg f = (p b).avg f := by
  rw [a.aim_eq];simp [a.off b (Or.inr rfl)]

theorem tilt (a : Permit p S b i r) (f : (κ → Ω) → ℝ) :
    (Law.pi p).avg (fun Y => BH.sheet S r Y * f Y) = (Law.pi a.aim).avg f := by
  apply sum_congr rfl
  intro Y _
  have he : BH.sheet S r Y = ∏ j, r j (Y j) :=
    prod_subset (subset_univ _) (fun j _ hj => a.off j (Or.inl hj) _)
  simp only [he,Law.pi,aim,prod_mul_distrib]
  ring

end Permit

theorem Law.pi_swap_one (p : κ → Law Ω) (i : κ) (q : Law Ω) (f : (κ → Ω) → ℝ) :
    (Law.pi (Function.update p i q)).avg f =
      (Law.pi p).avg (fun A => q.avg fun a => f (Function.update A i a)) := by
  rw [Law.pi_update _ i f,Function.update_self]
  apply Law.pi_local _ _ (I := {i}ᶜ)
  · intro A B h
    have he (x) : Function.update A i x = Function.update B i x := by
      ext j
      by_cases hj : j=i
      · simp [hj]
      simp [hj,h j (by simp [hj])]
    simp only [he]
  intro j hj
  rw [Function.update_of_ne (by simpa using hj)]

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

theorem restore (P : Port κ Ω T) (b : κ) (f : T → (κ → Ω) → ℝ) :
    (P.law b).avg (fun x => (Law.pi (P.fixed b x)).avg (f x)) =
      (Law.pi P.prior).avg (fun A => f (P.scan A b) A) := by
  unfold fixed
  simp only [Law.pi_swap_one]
  rw [Law.pi_update P.prior b (fun A => f (P.scan A b) A),
    Law.swap _ _ (fun x A => (P.fly b x).avg (fun a => f x (Function.update A b a)))]
  apply Law.congr
  intro A _
  rw [prior,Law.mix_avg]
  apply Law.congr
  intro x hx
  apply Law.congr
  intro a ha
  rw [scan,Function.update_self,P.recovery b x hx a ha]

theorem switch (P : Port κ Ω T) {S : Finset κ} (a : Permit P.law S b i r)
    (z : (κ → Ω) → ℝ) (f : (κ → T) → ℝ) :
    (Law.pi a.aim).avg (fun Y => (Law.pi (P.fixed b (Y i))).avg z * f Y) =
    (Law.pi P.prior).avg (fun A => z A *
      (Law.pi a.aim).avg (fun Y => f (Function.update Y i (P.scan A b)))) := by
  rw [Law.pi_update a.aim i (fun Y => (Law.pi (P.fixed b (Y i))).avg z * f Y)]
  have he (Y) :
      (a.aim i).avg (fun x => (Law.pi (P.fixed b ((Function.update Y i x) i))).avg z *
        f (Function.update Y i x)) =
      (Law.pi P.prior).avg (fun A => z A * f (Function.update Y i (P.scan A b))) := by
    simp only [Function.update_self,a.carry]
    simpa only [Law.mul] using P.restore b (fun x A => z A*f (Function.update Y i x))
  simp_rw [he]
  rw [Law.swap _ _ (fun Y A => z A*f (Function.update Y i (P.scan A b)))]
  simp only [Law.smul]

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

theorem restricted {S : Finset κ} {z : (κ → Ω) → ℝ} (hz : Knows S z)
    (p : κ → Law Ω) (A : κ → Ω) :
    (res S p A).avg z = (Law.pi p).avg z := by
  rw [res_avg]
  simp only [hz.patch_eq]

theorem move_local (P : Port κ Ω T) {S : Finset κ} (a : Permit P.law S b i r)
    {z : (κ → Ω) → ℝ} (hk : Knows S z) (hz : ∀ A, 0 < z A) (f : (κ → T) → ℝ) :
    (Law.pi P.prior).avg (fun A => z A * P.likelihood S r b i z A * f (P.scan A)) =
    (Law.pi P.prior).avg (fun A => z A *
      (Law.pi a.aim).avg (fun Y => f (Function.update Y i (P.scan A b)))) := by
  rw [← P.switch a z f,← a.tilt (fun Y => (Law.pi (P.fixed b (Y i))).avg z * f Y)]
  unfold likelihood
  rw [P.lift (fun Y A => z A*P.ticket S r b i z Y A*f Y)]
  apply Law.congr
  intro Y _
  have hh := (Law.pi (P.sample Y)).pos hz
  simp only [ticket,Gas.quotient,restricted hk,Law.mul]
  field_simp

theorem move_res (P : Port κ Ω T) {S : Finset κ} (a : Permit P.law S b i r)
    {z : (κ → Ω) → ℝ} (hz : ∀ A, 0 < z A) (f : (κ → T) → ℝ) (A : κ → Ω) :
    (res S P.prior A).avg (fun B => z B * P.likelihood S r b i z B * f (P.scan B)) =
    (res S P.prior A).avg (fun B => z B *
      (Law.pi a.aim).avg (fun Y => f (patch S (Function.update Y i (P.scan B b)) (P.scan B)))) := by
  let v := fun B => z (patch S B A)
  have hv : Knows S v := by
    intro X Y he
    unfold v
    have : patch S X A = patch S Y A := by
      ext i;by_cases hi : i ∈ S <;> simp [patch,hi,he]
    rw [this]
  have he (B) : P.likelihood S r b i z (patch S B A) = P.likelihood S r b i v B :=
    P.local_likelihood (Subset.refl S) a A B zero_lt_one (fun _ => (one_mul _).symm)
  have hx (B) : P.scan (patch S B A) = patch S (P.scan B) (P.scan A) := by
    ext j;by_cases hj : j ∈ S <;> simp [patch,scan,hj]
  have ht (X Y Z : κ → T) : patch S X (patch S Y Z) = patch S X Z := by
    ext j;by_cases hj : j ∈ S <;> simp [patch,hj]
  rw [res_avg,res_avg]
  simp only [he,hx,patch_yes a.marked,ht]
  exact P.move_local a hv (fun _ => hz _) (fun Y => f (patch S Y (P.scan A)))

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

theorem move (P : Port κ Ω T) {S : Finset κ} (a : Permit P.law S b i r)
    {z : (κ → Ω) → ℝ} (hz : ∀ A, 0 < z A) (f : (κ → T) → ℝ) :
    (Law.pi P.prior).avg (fun B => z B * P.likelihood S r b i z B * f (P.scan B)) =
    (Law.pi P.prior).avg (fun B => z B *
      (Law.pi a.aim).avg (fun Y => f (patch S (Function.update Y i (P.scan B b)) (P.scan B)))) := by
  rw [← res_fubini S P.prior,← res_fubini S P.prior
    (fun B => z B * (Law.pi a.aim).avg (fun Y =>
      f (patch S (Function.update Y i (P.scan B b)) (P.scan B))))]
  exact congrArg _ (funext fun A => P.move_res a hz f A)

theorem mass (P : Port κ Ω T) {S : Finset κ} (a : Permit P.law S b i r)
    {z : (κ → Ω) → ℝ} (hz : ∀ A, 0 < z A) :
    (Law.pi P.prior).avg (fun B => z B * P.likelihood S r b i z B) =
    (Law.pi P.prior).avg z := by
  simpa only [Law.const,mul_one] using P.move a hz (fun _ => 1)

theorem renamed (P : Port κ Ω T) {S : Finset κ} (a : Permit P.law S b i r)
    {z : (κ → Ω) → ℝ} (hz : ∀ A, 0 < z A) (f : κ → (κ → T) → ℝ)
    (hf : ∀ Y, f b Y = f i (Y ∘ Equiv.swap b i)) :
    (Law.pi P.prior).avg (fun B => z B * P.likelihood S r b i z B * f b (P.scan B)) =
    (Law.pi P.prior).avg (fun B => z B * (Law.pi a.aim).avg (fun Y =>
      (P.law b).avg fun x => f i (patch (S.erase b) (Function.update Y i x) (P.scan B)))) := by
  rw [P.move a hz (f b)]
  apply Law.congr
  intro B _
  rw [Law.pi_update a.aim b (fun Y => f b (patch S (Function.update Y i (P.scan B b)) (P.scan B)))]
  congr 1
  apply Law.congr
  intro Y _
  rw [a.own]
  apply Law.congr
  intro x _
  rw [hf]
  congr 1
  ext k
  by_cases hk : k=b
  · simp [hk,a.index,patch]
  by_cases hi : k=i
  · simp [hi,a.diff,a.diff.symm,patch,a.marked,a.index]
  simp [Equiv.swap_apply_of_ne_of_ne hk hi,patch,hk,hi]

end Port

end

end BH

end

/-!
## Weighted two-family bound with a common linear correction on tag positions
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

variable {I J C U : Finset κ} {p : κ → Law Ω} {b i j : κ} {r s w : κ → Ω → ℝ}

omit [Fintype κ] in
theorem Modest.agree {v : κ → Ω → ℝ} (a : Modest I p w i)
    (he : ∀ j ∈ I, v j = w j) : Modest I p v i := by
  exact ⟨fun j hj => he j hj ▸ a.nn j hj,fun j hj => by rw [he j hj];exact a.total j hj,
    fun j hj => by rw [he j hj];exact a.cap j hj⟩

theorem Permit.invoice (a : Permit p (I ∪ C) b i r) (d : Permit p (J ∪ C) b j s)
    (t : Trio U I J C) (h : b ∈ C) (hw : Centered p C w)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (v : κ → κ → Ω → Ω → ℝ) (hv' : ∀ i ∈ I, ∀ j ∈ J, ∀ x y, 0 ≤ v i j x y)
    (hl : ∀ A : κ → Ω, ∀ i ∈ I, ∀ x, ∑ j ∈ J, v i j x (A j) ≤ 1/10000)
    (hr : ∀ A : κ → Ω, ∀ j ∈ J, ∀ x, ∑ i ∈ I, v i j (A i) x ≤ 1/10000) :
    (Law.pi p).avg (fun A => f (A b) * (BH.sheet U (carriers C b i j r s w) A *
      Real.exp (412/100*pairedSum I J v A A))) ≤
    (297/100)^(C.erase b).card * ((p b).avg (fun x => f x*(w b x)⁻¹)) * Real.exp (17*
      (∑ i ∈ I, ∑ j ∈ J, (p i).avg fun x => (p j).avg (v i j x)) + 13/10000) := by
  have h₁ := a.modest d t h hw
  have h₂ := d.modest a t.swap h hw
  rw [carriers_swap] at h₂
  let W := carriers C b i j r s w
  let V l x := liftAt f b l x * W l x
  have hn l x : 0 ≤ V l x := mul_nonneg (ite_nonneg (hf x) zero_le_one)
    (a.carriers_nn d h hw.pos _ _)
  have hv l (hl : l ≠ b) : V l = W l := funext fun x => by simp [V,liftAt,hl]
  have he (A : κ → Ω) : f (A b) * BH.sheet U W A = BH.sheet U V A := by
    simp only [BH.sheet,V,prod_mul_distrib,lift_prod (t.common h)]
  have hx := t.bilinear
    (h₁.agree fun l hl => hv l (by rintro rfl;exact disjoint_left.mp t.ic hl h))
    (h₂.agree fun l hl => hv l (by rintro rfl;exact disjoint_left.mp t.jc hl h))
    (fun l _ => hn l) v hv' hl hr
  simp only [← mul_assoc,show carriers C b i j r s w = W from rfl,he]
  apply hx.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← prod_erase_mul _ _ h]
  have hb : V b = fun x => f x*(w b x)⁻¹ := by
    ext x
    simp [V,W,carriers,liftAt,h,a.diff.symm,d.diff.symm,a.off b (Or.inr rfl),d.off b (Or.inr rfl)]
  rw [hb]
  have hp := (p b).nonneg (hn b)
  rw [hb] at hp
  apply mul_le_mul_of_nonneg_right _ hp
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => Law.nonneg _ (hn _))
    fun l hl => by rw [hv _ (mem_erase.mp hl).1]; exact a.shared d h hw l (mem_erase.mp hl).2

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

theorem receipt (a : Permit P.law (I ∪ C) b i r) (a' : Permit P.law (J ∪ C) b j s)
    (f : T → ℝ) (hf : ∀ x, 0 ≤ f x) (h : b ∈ C) (ha : ∀ Y, G.Shield U I J C d e m (P.sample Y))
    (hs : ∀ Y, G.SparseRows U (P.sample Y)) (hp : G.Shield U I J C d e m P.prior) :
    (Law.pi P.prior).avg (fun A => f (P.scan A b) * (G.pure U (d+e) A *
      P.likelihood (I ∪ C) r b i (G.pure U (d+e)) A *
      P.likelihood (J ∪ C) s b j (G.pure U (d+e)) A)) ≤
      (((P.law b).avg (fun x => f x*(P.balanced d b x)⁻¹))/(1023/1000) * (1025/1000 * (298/100)^(C.erase b).card *
        Real.exp (429/100*(∑ l ∈ U, m l)+191/10*G.bill I J P.prior))) *
        (Law.pi P.prior).avg (G.pure U (d+e)) := by
  have t := hp.trio
  have hh := a.invoice a' t h (centered ha) f hf (P.rate G)
    (fun l _ k _ => P.rate_nn G l k)
    (fun Y l hl => rate_bound hs t.swap.left Y l (t.left hl))
    (fun Y k hk x => by
      simp_rw [P.rate_swap G _ k _ x]
      exact rate_bound hs t.left Y k (t.swap.left hk) x)
  rw [P.rate_avg G] at hh
  have h₀ := (Law.pi P.law).mono fun Y =>
    mul_le_mul_of_nonneg_left (ticket_bound a a' h Y (ha Y) (hs Y)) (hf (Y b))
  have aux (x : T) (y z w : ℝ) : f x * (y*z*w) = y*z*(f x*w) := by ring
  simp only [aux] at h₀
  simp only [← Law.smul _ (f _)] at h₀
  rw [← P.lift (fun Y A => f (Y b) * (G.pure U (d+e) A *
      P.ticket (I ∪ C) r b i (G.pure U (d+e)) Y A *
      P.ticket (J ∪ C) s b j (G.pure U (d+e)) Y A)),Law.smul] at h₀
  have hz := (Law.pi P.prior).pos (G.pure_pos U (d+e))
  have he := ticket_constants (L := ∑ l ∈ U, m l) (E := Gas.expense U C m)
    (G.bill_nn I J P.prior) (C.erase b).card (by
      rw [Gas.expense,← Nat.cast_add_one,card_erase_add_one h])
  have hpw := (P.law b).nonneg (fun x => mul_nonneg (hf x) (inv_nonneg.mpr ((centered ha).pos b h x).le))
  apply h₀.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (div_nonneg hpw (by norm_num : 0 ≤ (1023:ℝ)/1000))) hz.le)
  have hm := (Law.pi P.prior).pos (G.sea_pos U I J d)
  apply (mul_le_mul_of_nonneg_left hh (mul_nonneg (Real.exp_pos _).le hm.le)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.full (Real.exp_pos _).le)
    (by positivity)).trans_eq
  ring



end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

def truncation (P : Port κ Ω T) (G : Gas κ Ω) (b : κ) (Z : κ → Ω) (x : T) :=
  max (100/135) (P.z (G.outside ∅ Z) b x)

def adjustment (P : Port κ Ω T) (G : Gas κ Ω) (b : κ) (Z : κ → Ω) (f : T → ℝ) :=
  (P.law b).avg (fun x => f x*(unitMean (P.law b) (P.truncation G b Z) x)⁻¹) / (1023/1000)

theorem window (P : Port κ Ω T) (G : Gas κ Ω) (b : κ) (Z : κ → Ω) :
    Windowed (P.truncation G b Z) :=
  ⟨fun _ => le_max_left _ _,fun _ => max_le (by norm_num) <|
    (Law.mono _ (fun _ => Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (G.outside_nn ∅ Z b _)))).trans_eq (Law.const _ _)⟩

theorem adjust_nn (P : Port κ Ω T) (G : Gas κ Ω) (b : κ) (Z : κ → Ω)
    {f : T → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ P.adjustment G b Z f :=
  div_nonneg (Law.nonneg _ fun x => mul_nonneg (hf x) (inv_nonneg.mpr
    ((show (0:ℝ) ≤ 100/135 by norm_num).trans (((P.window G b Z).bounds _ x).1)))) (by norm_num)

theorem adjust_all (P : Port κ Ω T) (G : Gas κ Ω) (b : κ) (Z : κ → Ω) :
    P.adjustment G b Z (fun _ => 1) ≤ 1 := by
  simp only [adjustment,one_mul]
  exact (div_le_one (by norm_num)).mpr ((P.window G b Z).inv _)

theorem adjust_add (P : Port κ Ω T) (G : Gas κ Ω) (b : κ) (Z : κ → Ω) (f g : T → ℝ) :
    P.adjustment G b Z (fun x => f x+g x) = P.adjustment G b Z f + P.adjustment G b Z g := by
  simp only [adjustment,add_mul,Law.add,add_div]

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

theorem z_compare (A Z : κ → Ω) (hZ : ∀ i ∉ U, Z i = A i)
    (ha : ∀ Y, G.Shield U I J C d e m (P.sample Y)) (h : b ∈ C)
    (he : d+e = G.outside U A) (x : T) :
    P.truncation G b Z x ≤ P.z d b x ∧
    P.z d b x ≤ P.truncation G b Z x + (m b + 1/10000) := by
  have ht := ha (fun _ => x)
  have hb := ht.trio.common h
  let u (a : Ω) := ∑ j ∈ U, G.v b j a (Z j)
  have hu (a : Ω) : 0 ≤ u a := sum_nonneg fun _ _ => G.nn _ _ _ _
  have hv (a : Ω) : G.outside ∅ Z b a = d b a + (e b a + u a) := by
    rw [← add_assoc,show d b a + e b a = G.outside U A b a from congrFun (congrFun he b) a,Gas.outside,Gas.outside,compl_empty,
      ← sum_add_sum_compl U]
    unfold u
    rw [add_comm _ (∑ j ∈ U, _)]
    exact congrArg _ (sum_congr rfl (fun j hj => by rw [hZ _ (mem_compl.mp hj)]))
  refine ⟨max_le ((z_bounds ha h).lower x) (Law.mono _ fun a => Real.exp_le_exp.mpr
    (neg_le_neg (by rw [hv];exact le_add_of_nonneg_right (add_nonneg (ht.residual b hb a) (hu a))))),?_⟩
  have hm : (P.fly b x).avg u ≤ 1/10000 := by
    unfold u
    rw [Law.sum]
    exact ht.small b hb Z
  have hh : (P.fly b x).avg (fun a => e b a + u a) ≤ m b + 1/10000 := by
    rw [Law.add];exact add_le_add (ht.spent b hb) hm
  apply le_trans _ (add_le_add (le_max_right _ _) hh)
  unfold z
  rw [← Law.add]
  apply Law.mono
  intro a
  rw [hv,neg_add,Real.exp_add]
  have h₁ := Real.add_one_le_exp (-(e b a+u a))
  have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht.nn b hb a))
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-d b a)).le,
    mul_le_mul_of_nonneg_right h₂ (add_nonneg (ht.residual b hb a) (hu a))]

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

theorem adjust_le (A Z : κ → Ω) (hZ : ∀ i ∉ U, Z i = A i)
    (ha : ∀ Y, G.Shield U I J C d e m (P.sample Y)) (h : b ∈ C)
    (he : d+e = G.outside U A) (f : T → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (P.law b).avg (fun x => f x*(P.balanced d b x)⁻¹)/(1023/1000) ≤
      P.adjustment G b Z f * Real.exp (143/100*(m b + 1/10000)) := by
  let p := P.law b
  let w := P.truncation G b Z
  let δ := m b + 1/10000
  have hv : Windowed w := P.window G b Z
  have hl := z_compare A Z hZ ha h he
  have hm : 0 ≤ m b := by
    have ho := (ha (fun _ => P.read b (A b)))
    exact (Law.nonneg _ (ho.residual b (ho.trio.common h))).trans (ho.spent b (ho.trio.common h))
  have hp : 100/135 ≤ p.avg w := by
    simpa only [Law.const] using p.mono hv.lower
  have hx : p.avg (P.z d b) ≤ p.avg w * Real.exp (143/100 * δ) := by
    have hy := p.mono fun x => (hl x).2
    rw [Law.add,Law.const] at hy
    apply (show p.avg (P.z d b) ≤ p.avg w + δ from hy).trans
    have hh : 0 ≤ δ := by unfold δ;positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (by linarith only [hp] : 0 ≤ p.avg w))
    linarith only [mul_le_mul_of_nonneg_right hp hh,hh]
  unfold adjustment
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← Law.mul]
  apply Law.mono
  intro x
  simp only [balanced,unitMean,inv_div,mul_assoc,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (hf x)
  rw [div_mul_eq_mul_div] at hx
  exact div_le_div₀ (by exact mul_nonneg (p.pos hv.pos).le (Real.exp_pos _).le) hx
    (hv.pos x) (hl x).1

end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

variable {B : κ → Prop} {c : κ → κ → ℝ}

def invoiceCost (z w : ℝ) (j : ℕ) :=
  1026/1000 * (298/100)^j * Real.exp (572/100*z + 191/10*w)

theorem invoiceCost_nn (z w : ℝ) (j : ℕ) : 0 ≤ invoiceCost z w j := by
  unfold invoiceCost;positivity

theorem invoiceCost_le {z v w u : ℝ} (h : z ≤ v) (h' : w ≤ u) (j : ℕ) :
    invoiceCost z w j ≤ invoiceCost v u j := by
  unfold invoiceCost;gcongr

theorem local_receipt (a : Permit P.law (I ∪ C) b i r) (a' : Permit P.law (J ∪ C) b j s)
    (f : T → ℝ) (hf : ∀ x, 0 ≤ f x) (h : b ∈ C) (hc : ∀ Y, G.Ceiling U c (P.sample Y))
    (A : κ → Ω) (hm : ∀ Y, G.Charged U I J C B m (G.outside U A) (P.sample Y)) :
    (res U P.prior A).avg (fun Z => f (P.scan Z b) * (G.weight Z *
      P.likelihood (I ∪ C) r b i G.weight Z *
      P.likelihood (J ∪ C) s b j G.weight Z)) ≤
      ((P.law b).avg (fun x => f x * (P.balanced (Gas.quietPart B m (G.outside U A)) b x)⁻¹) /
        (1023/1000) * factor G P I J C b (∑ i ∈ U, m i)) * (res U P.prior A).avg G.weight := by
  have ha := (base_charged hm).shield (base_ceiling hc) (G.outside_nn U A)
  have he := receipt a a' f hf h
    (fun Y => (hm Y).shield (hc Y) (G.outside_nn U A)) (fun Y => (hc Y).sparse) ha
  rw [Gas.restoredPart] at he
  have ht := ha.trio
  rw [res_avg,res_avg]
  have hh : ∀ Z, P.scan (patch U Z A) b = P.scan Z b := fun Z => congrArg _ (patch_yes (ht.common h) _ _)
  simp only [hh,P.local_likelihood (union_subset ht.left ht.common) a A _ (Real.exp_pos _)
      (G.weight_res U A),
    P.local_likelihood (union_subset ht.swap.left ht.common) a' A _ (Real.exp_pos _)
      (G.weight_res U A),
    G.weight_res,mul_assoc (Real.exp _),mul_left_comm (f _) (Real.exp _),Law.smul _ (Real.exp _)]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [mul_assoc,factor] using he



end Port

end

section

variable {κ Ω T : Type} [Fintype κ] [Fintype Ω] [Fintype T]

namespace Port

variable {U I J C : Finset κ} {P : Port κ Ω T} {G : Gas κ Ω}
  {d e : κ → Ω → ℝ} {m : κ → ℝ} {i j b : κ} {r s : κ → T → ℝ}

theorem receipt_two (a : Permit P.law (I ∪ C) b i r) (a' : Permit P.law (J ∪ C) b j s)
    (f : T → ℝ) (hf : ∀ x, 0 ≤ f x) (h : b ∈ C) {c : κ → κ → ℝ}
    (hc : ∀ Y, G.Ceiling U c (P.sample Y))
    (fee : (κ → Ω) → ℝ)
    (hm : ∀ A, ∃ B m, (∀ Y, G.Charged U I J C B m (G.outside U A) (P.sample Y)) ∧
      ∀ Z, (∀ k ∉ U, Z k = A k) → (∑ l ∈ U, m l) ≤ fee Z) :
    (Law.pi P.prior).avg (fun Z => f (P.scan Z b) * (G.weight Z *
      P.likelihood (I ∪ C) r b i G.weight Z *
      P.likelihood (J ∪ C) s b j G.weight Z)) ≤
      (Law.pi P.prior).avg (fun Z => P.adjustment G b Z f *
        invoiceCost (fee Z) (G.bill I J P.prior) (C.erase b).card * G.weight Z) := by
  rw [← res_fubini U P.prior,← res_fubini U P.prior
    (fun Z => P.adjustment G b Z f *
        invoiceCost (fee Z) (G.bill I J P.prior) (C.erase b).card * G.weight Z)]
  apply Law.mono
  intro A
  obtain ⟨B,m,hm,hm'⟩ := hm A
  apply (local_receipt a a' f hf h hc A hm).trans
  rw [← Law.smul,res_avg,res_avg]
  apply Law.mono
  intro Z
  have hZ : ∀ i ∉ U, patch U Z A i = A i := fun i hi => patch_no hi _ _
  apply mul_le_mul_of_nonneg_right _ (G.weight_pos _).le
  have ha := fun Y => (hm Y).shield (hc Y) (G.outside_nn U A)
  have ht := (hm (P.scan Z))
  have hM : m b ≤ ∑ l ∈ U, m l := single_le_sum ht.nn (ht.trio.common h)
  unfold factor
  apply (mul_le_mul_of_nonneg_right (adjust_le A _ hZ ha h (Gas.restoredPart _ _ _) f hf)
    (by positivity)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.adjust_nn G b _ hf)
  have he : Real.exp (143/10^6) * (1025/1000) ≤ 1026/1000 := by
    linarith only [Real.exp_bound_div_one_sub_of_interval (by norm_num)
      (by norm_num : (143:ℝ)/10^6 < 1)]
  have hδ : 143/100*(m b + 1/10000) + (429/100*(∑ l ∈ U, m l)+191/10*G.bill I J P.prior) ≤
      143/10^6 + (572/100*fee (patch U Z A) + 191/10*G.bill I J P.prior) := by
    linarith only [hm' _ hZ,hM]
  rw [mul_left_comm,← Real.exp_add, invoiceCost]
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδ) (by positivity)).trans
  rw [Real.exp_add,← mul_assoc,mul_comm _ (Real.exp (143/10^6)),← mul_assoc]
  gcongr

end Port

end

end BH

end
