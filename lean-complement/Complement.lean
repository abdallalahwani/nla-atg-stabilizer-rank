import Origin

/-!
# Complement decoding for a conditional approximate stabilizer-rank bound

Main statement: Projector.Fold.complement_bound. The explicit parameter
Projector.Fold.Geometry is external. See README.md for its interpretation.
-/

/-! ## TPhase -/
noncomputable section
namespace Projector.Grouped
open Finset
open scoped ComplexConjugate
variable {k R : ℕ}

def phaseT (x : Bits k) := ∏ i, ζ ^ (x i).val
lemma unit_z : Complex.normSq ζ = 1 := by
  unfold ζ
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  norm_num [Complex.div_re,Complex.mul_re]

lemma unit_ph (x : Bits k) : Complex.normSq (phaseT x) = 1 := by
  simp [phaseT,map_prod,map_pow,unit_z]
lemma cancel_ph (x : Bits k) : phaseT x * conj (phaseT x) = 1 := by
  rw [Complex.mul_conj, unit_ph]; norm_num
lemma target (x : Bits k) : T k x = normBell k * phaseT x := by
  have hc : (Fintype.card (Bits k) : ℝ) = 2^k := by simp [Bits,Bit,ZMod.card]
  have hs : Real.sqrt ((2:ℝ)^k) = (Real.sqrt 2)^k := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]
  simp only [T,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    normBell,hc,hs,Complex.ofReal_pow,phaseT,ζ]
  ring

def twirlInput (v : Bits k → ℂ) (u x : Bits k) :=
  (phaseT x * conj (phaseT (x+u))) * v (x+u)

lemma ratio (x : Bit) : ζ ^ x.val * conj (ζ ^ (x+1).val) = conj ζ * iph 1 x := by
  have h : ζ * conj ζ = 1 := by rw [Complex.mul_conj,unit_z]; simp
  rcases binary x with rfl | rfl
  · simp [iph_zero, show (1 : Bit).val = 1 by decide]
  · simp only [bit_add, ZMod.val_zero, pow_zero, map_one, mul_one, iph_one,
      show (1 : Bit).val = 1 by decide, pow_one]
    rw [← zeta2]
    linear_combination -ζ * h

lemma twirl_span {v : Bits k → ℂ} (h : Span v R) (u : Bits k) :
    Span (twirlInput v u) R := by
  apply (h.pull LinearMap.id u).phase
  simp only [phaseT,map_prod,← prod_mul_distrib]
  apply ray_prod Finset.univ (fun i (x : Bits k) => ζ ^ (x i).val * conj (ζ ^ (x i + u i).val))
  intro i
  rcases binary (u i) with hh | hh
  · have h1 (b : Bit) : ζ ^ b.val * conj (ζ ^ b.val) = 1 := by
      rw [Complex.mul_conj,map_pow,unit_z];simp
    simp only [hh,add_zero,h1]
    exact ⟨⊤,0,1,fun _ => 0,⟨0,by simp⟩,by simp⟩
  · simp only [hh,ratio]
    exact ray_scale (ray_linear (phase_bit 1) (LinearMap.proj i : Bits k →ₗ[Bit] Bit)) _

def inBasis (v : Bits k → ℂ) (x : Bits k) := conj (phaseT x) * v x
def coeffs (v : Bits k → ℂ) := walsh (inBasis v)
def fault (e p : Bits k) := sign (dot p e) * T k p

lemma coeffs_norm (v : Bits k → ℂ) : ∑ e, Complex.normSq (coeffs v e) = sqNorm v := by
  change sqNorm (walsh (inBasis v)) = _
  rw [norm_walsh]
  simp [sqNorm,inBasis,Complex.normSq_mul,Complex.normSq_conj,unit_ph]
lemma expand_fault (v : Bits k → ℂ) (p : Bits k) :
    v p = ∑ e, coeffs v e * fault e p := by
  have h := walsh_inv (inBasis v) p
  change normBell k*(∑ e, sign (dot p e)*coeffs v e) = conj (phaseT p)*v p at h
  calc
    _ = phaseT p*(normBell k*(∑ e, sign (dot p e)*coeffs v e)) := by
      rw [h, ← mul_assoc, cancel_ph, one_mul]
    _ = _ := by
      simp only [mul_sum, fault, target]
      apply sum_congr rfl
      intros
      ring

lemma twirl_T (u p : Bits k) : twirlInput (T k) u p = T k p := by
  rw [twirlInput,target,target]
  linear_combination phaseT p * normBell k * cancel_ph (p+u)

lemma twirl_fault (u p e : Bits k) :
    twirlInput (fault e) u p = sign (dot u e)*fault e p := by
  have h := twirl_T u p
  unfold twirlInput at *
  simp only [fault,dot_add,sign_add]
  linear_combination sign (dot p e)*sign (dot u e)*h

lemma twirl_expansion (v : Bits k → ℂ) (u p : Bits k) :
    twirlInput v u p = T k p +
    ∑ e, (sign (dot u e) * coeffs (v-T k) e)*fault e p := by
  have h (e : Bits k) := twirl_fault u p e
  have h0 := twirl_T u p
  have hh := expand_fault (v-T k) (p+u)
  rw [Pi.sub_apply] at hh
  unfold twirlInput at *
  rw [← sub_eq_iff_eq_add', ← h0, ← mul_sub, hh, mul_sum]
  apply sum_congr rfl
  intro e _
  linear_combination coeffs (v-T k) e * h e

def overlap (v : Bits k → ℂ) := ∑ x, v x * conj (T k x)
lemma mean_zero (v : Bits k → ℂ) (h : overlap v = 0) (x : Bits k) :
    ∑ u, twirlInput v u x = 0 := by
  have hn : normBell k ≠ 0 := by
    intro he
    have := normal k
    simp [he] at this
  have ht : conj (normBell k) = normBell k := by simp [normBell]
  have hh : ∑ y, conj (phaseT y) * v y = 0 := by
    apply (mul_eq_zero.mp (show normBell k * (∑ y, conj (phaseT y)*v y) = 0 from ?_)).resolve_left hn
    rw [← h, overlap, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [target,map_mul,ht]
    ring
  simp only [twirlInput,mul_assoc,← mul_sum]
  exact mul_eq_zero_of_right _ ((Equiv.sum_comp (Equiv.addLeft x) (fun y => conj (phaseT y)*v y)).trans hh)

lemma twirl_norm (v : Bits k → ℂ) (u : Bits k) :
    sqNorm (twirlInput v u) = sqNorm v := by
  simp only [sqNorm, twirlInput, Complex.normSq_mul, Complex.normSq_conj,unit_ph,one_mul]
  exact Equiv.sum_comp (Equiv.addRight u) (fun x => Complex.normSq (v x))
end Projector.Grouped
end

/-! ## Constants -/
noncomputable section
namespace Projector.Fold
open Finset Real
set_option maxHeartbeats 1800000

def scale : ℝ := 1/1000000
def wire (v : ℝ) := Real.sqrt (1 - 2*scale*(0.6*v+0.8*height v) + scale^2)
def s : ℝ := 0.0556

lemma wireU : wire 0.8 ≤ 1-0.959999*scale := by
  have hv : height 0.8 = 0.6 := by
    unfold height
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  unfold wire
  rw [hv, Real.sqrt_le_iff]; unfold scale; norm_num

lemma wireV : wire 0.575 ≤ 1-0.99952*scale := by
  have hv : 0.8181534 ≤ height 0.575 := by
    unfold height; apply Real.le_sqrt_of_sq_le; norm_num
  unfold wire scale
  rw [Real.sqrt_le_iff]; constructor
  · norm_num
  · linarith

lemma lowLog {x y : ℝ} (hx : 0 < x) (hy : Real.exp y ≤ x) :
    y ≤ Real.log x := (Real.le_log_iff_exp_le hx).mpr hy

lemma upLog {x y : ℝ} (hx : 0 < x) (hy : x ≤ Real.exp y) :
    Real.log x ≤ y := (Real.log_le_iff_le_exp hx).mpr hy

lemma log73 : 0.84729 ≤ Real.log (7/3) := by
  apply lowLog (by norm_num)
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=9) (by decide)).trans ?_
  norm_num [sum_range_succ,Nat.factorial]

lemma logSmall : -0.738 ≤ lg 0.6 ∧ lg 0.8 ≤ -0.32 := by
  have a : Real.log 0.6 ≥ -0.511 := by
    apply lowLog (by norm_num)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.511) 6
    norm_num [sum_range_succ,Nat.factorial] at h; linarith
  have b : Real.log 0.8 ≤ -0.222 := by
    apply upLog (by norm_num)
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (by positivity)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=4) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  unfold lg
  rw [le_div_iff₀ log2pos, div_le_iff₀ log2pos]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

lemma logMid : -0.03801 ≤ lg 0.974 ∧ lg 0.987 ≤ -0.01887 := by
  have a : Real.log 0.974 ≥ -0.026346 := by
    apply lowLog (by norm_num)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.026346) 4
    norm_num [sum_range_succ,Nat.factorial] at h; linarith
  have b : Real.log 0.987 ≤ -0.013081 := by
    apply upLog (by norm_num)
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (by positivity)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=4) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  unfold lg
  rw [le_div_iff₀ log2pos, div_le_iff₀ log2pos]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

lemma logCorr : -0.12974 ≤ lg 0.914 ∧ lg 0.957 ≤ -0.06340 := by
  have a : Real.log 0.914 ≥ -0.089927 := by
    apply lowLog (by norm_num)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.089927) 6
    norm_num [sum_range_succ,Nat.factorial] at h; linarith
  have b : Real.log 0.957 ≤ -0.043947 := by
    apply upLog (by norm_num)
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (by positivity)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=5) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  unfold lg
  rw [le_div_iff₀ log2pos, div_le_iff₀ log2pos]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
end Projector.Fold
end

/-! ## Average -/
noncomputable section
namespace Projector.Fold
open Finset
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def av (f : I → ℝ) := (∑ i, f i)/(Fintype.card I:ℝ)
lemma av_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)
omit [Nonempty I] in
lemma av_add (f g : I → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp only [av,sum_add_distrib,add_div]
omit [Nonempty I] [Fintype J] [Nonempty J] in
lemma av_sum (f : I → J → ℝ) (s : Finset J) :
    av (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, av (fun i => f i j) := by
  simp only [av]; rw [sum_comm,Finset.sum_div]
omit [Nonempty I] in
lemma av_mul (a : ℝ) (f : I → ℝ) : av (fun i => a*f i) = a*av f := by
  unfold av; rw [← mul_sum,mul_div_assoc]
omit [Nonempty I] in
lemma av_mul' (a : ℝ) (f : I → ℝ) : av (fun i => f i*a) = av f*a := by
  simp_rw [mul_comm _ a]; exact av_mul _ _
lemma av_const (a : ℝ) : av (fun _ : I => a) = a := by
  have hn : (Fintype.card I:ℝ) ≠ 0 := by positivity
  simp [av,mul_div_cancel_left₀ _ hn]
lemma av_choose (f : I → ℝ) : ∃ i, f i ≤ av f := by
  have h : ∑ i, f i ≤ ∑ _ : I, av f := by
    rw [sum_const,card_univ,nsmul_eq_mul,av,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨i,hi⟩
lemma av_nonneg {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg (fun i _ => h i)) (by positivity)

variable {r m : ℕ}
def cost (q : ℝ) (G : Code r m) := ∑ d ∈ univ.erase (0 : Bits r), q^wt (G d)
lemma cost_pos (G : Code r m) {q : ℝ} (h : 0 ≤ q) : 0 ≤ cost q G :=
  sum_nonneg fun _ _ => by positivity

lemma weight_sum (m : ℕ) (q : ℝ) : ∑ x : Bits m, q ^ wt x = (1+q)^m := by
  let g (i : Fin m) (b : Bit) := if b ≠ 0 then q else (1:ℝ)
  have he : ∀ x : Bits m, q^wt x = ∏ i, g i (x i) := by
    intro x
    unfold wt g
    rw [← Finset.prod_filter, prod_const]
  have hbit : (univ : Finset Bit) = {0, 1} := by decide
  have hg : ∀ i, ∑ b, g i b = 1+q := by intro i; rw [hbit]; simp [g]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ => Bit) g]
  simp [hg]

lemma avg_cost [Fintype (Code r m)] {q : ℝ} (hq : 0 < q) :
    av (fun G : Code r m => cost q G) ≤ (2:ℝ)^r*((1+q)/2)^m := by
  have h : ∀ d ∈ univ.erase (0:Bits r), av (fun G : Code r m => q^wt (G d)) = ((1+q)/2)^m := by
    intro d hd
    have hh := uniform_sum (evalCode m d) (uniform_bits (mem_erase.mp hd).1) (fun b => q^wt b)
    rw [weight_sum] at hh
    have hn : (Fintype.card (Bits m):ℝ) = 2^m := by simp [Bits, Bit, ZMod.card]
    rw [hn] at hh
    rw [av,div_pow,div_eq_div_iff (by positivity) (by positivity),mul_comm, mul_comm ((1+q)^m)]
    exact hh
  unfold cost
  rw [av_sum, sum_congr rfl h]
  apply (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)).trans
  simp [Bits,Bit,ZMod.card]

def expectCost (m r : ℕ) (q : ℝ) := (2:ℝ)^r*((1+q)/2)^m

lemma choose_three (m r : ℕ) :
    ∃ G : Code r m, cost 0.6 G ≤ 3*expectCost m r 0.6 ∧
       cost 0.974 G ≤ 3*expectCost m r 0.974 ∧ cost 0.914 G ≤ 3*expectCost m r 0.914 := by
  classical
  letI : Fintype (Code r m) := Fintype.ofInjective
    (fun G : Code r m => (G : Bits r → Bits m)) DFunLike.coe_injective
  let f (q : ℝ) (G : Code r m) := cost q G * (expectCost m r q)⁻¹
  have hp (q : ℝ) (hq : 0 < q) : 0 < expectCost m r q := by unfold expectCost; positivity
  have hn (q : ℝ) (hq : 0 < q) (G : Code r m) : 0 ≤ f q G :=
    mul_nonneg (cost_pos G hq.le) (inv_nonneg.mpr (hp q hq).le)
  have hu (q : ℝ) (hq : 0 < q) : av (f q) ≤ 1 := by
    unfold f
    rw [av_mul',← div_eq_mul_inv,div_le_iff₀ (hp q hq),one_mul]
    exact avg_cost hq
  obtain ⟨G,hG⟩ := av_choose (fun G => f 0.6 G + f 0.974 G + f 0.914 G)
  rw [av_add,av_add] at hG
  have hc : f 0.6 G + f 0.974 G + f 0.914 G ≤ 3 := by
    linarith [hu 0.6 (by norm_num),hu 0.974 (by norm_num),hu 0.914 (by norm_num)]
  have hq (q : ℝ) (hq : 0 < q) (hh : f q G ≤ 3) : cost q G ≤ 3*expectCost m r q := by
    rwa [← div_le_iff₀ (hp q hq),div_eq_mul_inv]
  refine ⟨G,hq _ (by norm_num) ?_, hq _ (by norm_num) ?_, hq _ (by norm_num) ?_⟩ <;>
    linarith [hn 0.6 (by norm_num) G,hn 0.974 (by norm_num) G,hn 0.914 (by norm_num) G]
end Projector.Fold
end

/-! ## Tilt -/
noncomputable section
namespace Projector.Fold
open Finset Real
set_option maxHeartbeats 1200000

def tilt (m w : ℝ) := 1+2*m/(3*w)
lemma tilt_pos {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) : 0 < tilt m w := by
  unfold tilt; positivity

lemma tilt_log {m w : ℝ} (hm : 0 < m) (hw : 0.375*m ≤ w) (hu : w ≤ m) :
    (0.03397*m ≤ s*w*lg (tilt m w)) ∨
    (0.01496*m - w*lg 0.974 ≤ s*w*lg (tilt m w)) := by
  have hp : 0 < w := by linarith
  have hf := tilt_pos hm.le hp
  have h := one_sub_inv_le_log_of_pos (div_pos hf (show (0:ℝ)<7/3 by norm_num))
  rw [log_div hf.ne' (by norm_num), inv_div] at h
  have h1 : (7/3)/tilt m w = 7*w/(3*w+2*m) := by
    unfold tilt; field_simp
  rw [h1] at h
  have hc : 0.84729*w + w*(1-7*w/(3*w+2*m)) ≤ w*log (tilt m w) := by
    nlinarith [mul_le_mul_of_nonneg_left log73 hp.le]
  by_cases hw' : m/2 ≤ w
  · left
    have ha : 0.8*(m/2-w) ≤ w*(1-7*w/(3*w+2*m)) := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hw')]
    unfold s lg; rw [← mul_div_assoc,le_div_iff₀ log2pos]
    nlinarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le hm.le]
  · right
    have ha : 0.4*(m/2-w) ≤ w*(1-7*w/(3*w+2*m)) := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ w-2*m/7 by linarith) (show 0 ≤ m/2-w by linarith)]
    apply le_trans (b:=0.01496*m + w*0.03801)
    · nlinarith [mul_le_mul_of_nonneg_left logMid.1 hp.le]
    unfold s lg; rw [← mul_div_assoc,le_div_iff₀ log2pos]
    nlinarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (show 0 ≤ 0.01496*m+w*0.03801 by positivity)]

lemma log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x - log y ≤ x/y-1 := by
  rw [← log_div hx.ne' hy.ne']; exact log_le_sub_one_of_pos (by positivity)

lemma perspective {w m d : ℝ} (hw : 0 < w) (hm : w ≤ m) (hd : 0 ≤ d) :
    w*log (1+2*m/(3*w)*d) ≤ m*log (1+2*d/3) := by
  have hp : 0 < m := by linarith
  have ht := log_ratio (show 0 < 1+2*m/(3*w)*d by positivity) (show 0 < 1+2*d/3 by positivity)
  have he : w*((1+2*m/(3*w)*d)/(1+2*d/3)-1) =
      (m-w)*(1-(1+2*d/3)⁻¹) := by field_simp; ring
  have hh := mul_le_mul_of_nonneg_left ht hw.le
  rw [he] at hh
  linarith [mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (show 0 < 1+2*d/3 by positivity))
    (sub_nonneg.mpr hm)]

def pairPass (d : ℝ) := (1-d)^2+d^2

lemma pair_pos (d : ℝ) : 0 < pairPass d := by
  unfold pairPass; nlinarith [sq_nonneg (d-1/2)]

lemma poly {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.2) :
    (1+2*d/3)^3*pairPass d ≤ 1 := by
  unfold pairPass
  have h3 := mul_le_mul_of_nonneg_right hu (sq_nonneg d)
  have h4 := mul_le_mul_of_nonneg_right hu (show 0 ≤ d^3 by positivity)
  have h5 := mul_le_mul_of_nonneg_right hu (show 0 ≤ d^4 by positivity)
  nlinarith [sq_nonneg d]

lemma tilted_moment {w m b : ℕ} (hw : 0 < w) (hm : w ≤ m) (hb : 3*b=m)
    {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.2) :
    (1-d+d*tilt m w)^w * pairPass d ^ b ≤ 1 := by
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have h := perspective hw' (by exact_mod_cast hm : (w:ℝ) ≤ m) hd
  have h1 := log_le_log (mul_pos (by positivity) (pair_pos d)) (poly hd hu)
  rw [log_mul (by positivity) (pair_pos _).ne',log_pow,log_one] at h1
  rw [show 1-d+d*tilt m w = 1+2*(m:ℝ)/(3*w)*d by unfold tilt; ring]
  have hp := pair_pos d
  rw [← log_le_log_iff (by positivity) zero_lt_one,log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_one]
  have he : (m:ℝ) = 3*b := by exact_mod_cast hb.symm
  rw [he] at h ⊢
  norm_num at h1
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) b) h1]
end Projector.Fold
end

/-! ## CodeChoice -/
noncomputable section
namespace Projector.Fold
open Finset Real
set_option maxHeartbeats 1300000
variable {m r : ℕ}
def miss (m w : ℕ) := (tilt m w)^(-(s*w:ℝ))
def Good (G : Code r m) : Prop :=
  (∀ d : Bits r, d ≠ 0 → 0.375*m ≤ (wt (G d) : ℝ)) ∧
  cost 0.914 G ≤ (2:ℝ)^(-0.02964*(m:ℝ)) ∧
  (∑ d ∈ univ.erase (0:Bits r), miss m (wt (G d))) ≤ (2:ℝ)^(-0.00005*(m:ℝ))

lemma ec {q a : ℝ} (hq : 0 < q) (h : lg ((1+q)/2) ≤ a) (m r : ℕ) :
    3*expectCost m r q ≤ (2:ℝ)^((r:ℝ)+2+a*m) := by
  apply (lg_le_iff (by unfold expectCost; positivity)).mp
  have ht := lg_mono (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ 2^(2:ℕ))
  rw [lg_pow] at ht
  unfold expectCost
  rw [lg_mul (by norm_num) (by positivity),lg_mul (by positivity) (by positivity),lg_pow,
      lg_natpow]
  norm_num at ht; nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) m)]

lemma miss_le {m w : ℕ} (hm : 0 < (m:ℝ)) (hw : 0.375*m ≤ (w:ℝ)) (hu : w ≤ m) :
    miss m w ≤ (2:ℝ)^(-0.03397*(m:ℝ)) + (2:ℝ)^(-0.01496*(m:ℝ))*0.974^w := by
  have ht := tilt_pos hm.le (by linarith : (0:ℝ)<w)
  have he : lg (miss m w) = -(s*w)*lg (tilt m w) := by
    unfold miss lg; rw [log_rpow ht,mul_div_assoc]
  rcases tilt_log hm hw (by exact_mod_cast hu) with hh|hh
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply (lg_le_iff (by unfold miss; positivity)).mp; linarith
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← log_le_log_iff (by unfold miss; positivity) (by positivity)]
    apply (div_le_div_iff_of_pos_right log2pos).mp
    change lg (miss m w) ≤ lg _
    rw [he,lg_mul (by positivity) (by positivity),lg_rpow,lg_natpow]
    linarith

theorem choose_code (hm : (10:ℝ)^12 ≤ m) (hr : (r:ℝ) = 0.03375*m) :
    ∃ G : Code r m, Good G := by
  obtain ⟨G,h1,h2,h3⟩ := choose_three m r
  have u1 := h1.trans (ec (by norm_num) (show lg ((1+(0.6:ℝ))/2) ≤ -0.32 by
     convert logSmall.2 using 1; norm_num) m r)
  have u2 := h2.trans (ec (by norm_num) (show lg ((1+(0.974:ℝ))/2) ≤ -0.01887 by
     convert logMid.2 using 1; norm_num) m r)
  have u3 := h3.trans (ec (by norm_num) (show lg ((1+(0.914:ℝ))/2) ≤ -0.06340 by
     convert logCorr.2 using 1; norm_num) m r)
  have hd : ∀ d : Bits r, d ≠ 0 → 0.375*m ≤ (wt (G d) : ℝ) := by
    intro d hn
    have he : (0.6:ℝ)^wt (G d) ≤ cost 0.6 G :=
      single_le_sum (f:=fun i => (0.6:ℝ)^wt (G i)) (by intros; positivity)
        (mem_erase.mpr ⟨hn,mem_univ _⟩)
    have hl := (lg_le_iff (by positivity)).mpr (he.trans u1)
    rw [lg_natpow] at hl
    linarith [mul_le_mul_of_nonneg_left logSmall.1 (Nat.cast_nonneg (α:=ℝ) (wt (G d)))]
  refine ⟨G,hd,u3.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)),?_⟩
  let p : ℝ := -0.00005*m - 1
  apply le_trans (sum_le_sum (g:=fun d => (2:ℝ)^(-0.03397*(m:ℝ)) +
    (2:ℝ)^(-0.01496*(m:ℝ))*0.974^wt (G d))
    (fun d h => miss_le (by linarith) (hd d (mem_erase.mp h).1)
      (by simpa [wt] using card_filter_le (s:=univ) (fun i => G d i ≠ 0))))
  rw [sum_add_distrib,← mul_sum]
  have e : (2:ℝ)^(-0.00005*(m:ℝ)) = 2^p+2^p := by
    rw [← mul_two,show -0.00005*(m:ℝ) = p+1 by unfold p; ring,
      Real.rpow_add (by norm_num),Real.rpow_one]
  rw [e]
  apply add_le_add
  · apply (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,
      show (Fintype.card (Bits r):ℝ) = 2^r by simp [Bits,Bit,ZMod.card],
      ← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold p; linarith)
  · apply (mul_le_mul_of_nonneg_left u2 (by positivity : 0 ≤ (2:ℝ)^(-0.01496*(m:ℝ)))).trans
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold p; linarith)
end Projector.Fold
end

/-! ## Layers -/
noncomputable section
namespace Projector.Fold
open Finset
set_option maxHeartbeats 1100000
variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def move (π : Perm n) (x : Bits n) : Bits n := x ∘ π
def slice (n w : ℕ) := univ.filter (fun v : Bits n => wt v = w)
lemma wt_bound (x : Bits n) : wt x ≤ n := by
  simpa [wt] using card_filter_le (s:=univ) (fun i => x i ≠ 0)
lemma perm_equal (x y : Bits n) (h : wt x = wt y) :
    ∃ π : Perm n, move π x = y := by
  let e := Fintype.equivOfCardEq (α := {i // y i ≠ 0}) (β := {i // x i ≠ 0})
    (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact h.symm)
  refine ⟨e.extendSubtype,?_⟩
  funext i
  change x (e.extendSubtype i) = y i
  by_cases hi : y i ≠ 0
  · have b : ∀ a b : Bit, a ≠ 0 → b ≠ 0 → a = b := by decide
    exact b _ _ (by rw [Equiv.extendSubtype_apply_of_mem e i hi]; exact (e ⟨i,hi⟩).property) hi
  · rw [Equiv.extendSubtype_apply_of_not_mem e i hi]
    exact (not_ne_iff.mp (e.toCompl ⟨i,hi⟩).property).trans (not_ne_iff.mp hi).symm

lemma slice_card (n j : ℕ) : (slice n j).card = n.choose j := by
  have he : (slice n j).card = (univ.powersetCard j : Finset (Finset (Fin n))).card := by
    apply card_bij (fun x _ => univ.filter (fun i => x i ≠ 0))
    · intro x hx; exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩
    · intro x _ y _ he
      funext i
      have h : x i ≠ 0 ↔ y i ≠ 0 := by simpa using Finset.ext_iff.mp he i
      exact (by decide : ∀ a b : Bit, (a ≠ 0 ↔ b ≠ 0) → a=b) _ _ h
    · intro a ha
      have he : (univ.filter (fun i => (if i ∈ a then (1:Bit) else 0) ≠ 0)) = a := by ext; simp
      refine ⟨fun i => if i ∈ a then 1 else 0,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
      exact congrArg Finset.card he |>.trans (mem_powersetCard.mp ha).2
  simpa using he

def prob (d : ℝ) (x : Bits n) := d^wt x*(1-d)^(n-wt x)
lemma prob_nonneg {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) (x : Bits n) : 0 ≤ prob d x :=
  mul_nonneg (by positivity) (pow_nonneg (by linarith) _)

lemma peak {w : ℕ} (hw : w ≤ n) (_hn : 0<n) {d : ℝ} (he : (n:ℝ)*d=w)
    (hd : 0 ≤ d) (hu : d ≤ 1) :
    1 ≤ ((n:ℝ)+1)*((n.choose w:ℝ)*(d^w*(1-d)^(n-w))) := by
  let f (i : ℕ) := (n.choose i:ℝ)*(d^i*(1-d)^(n-i))
  have recu (i : ℕ) (hi : i < n) : ∃ a : ℝ, 0 ≤ a ∧
      f i = a*((i:ℝ)+1)*(1-d) ∧ f (i+1) = a*(n-i:ℝ)*d := by
    have hp : 0 ≤ 1-d := by linarith
    refine ⟨(n.choose i:ℝ)*d^i*(1-d)^(n-(i+1))/(i+1:ℝ),by positivity,?_,?_⟩
    · unfold f; rw [show n-i=n-(i+1)+1 by omega,pow_succ]; field_simp
    · have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i)
      push_cast [Nat.cast_sub hi.le] at h
      unfold f
      rw [pow_succ]; field_simp
      linear_combination d^i*d*(1-d)^(n-(i+1))*h
  have hlow : ∀ i, i ≤ w → f i ≤ f w := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      obtain ⟨a,ha,h1,h2⟩ := recu i (by omega)
      apply le_trans _ ih
      rw [h1,h2,mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ha
      have h : (i:ℝ)+1 ≤ w := by exact_mod_cast hi
      linarith
  have hall (i : ℕ) (hi : i ≤ n) : f i ≤ f w := by
    by_cases h : i ≤ w
    · exact hlow i h
    have hwi : w ≤ i := by omega
    clear h
    induction i, hwi using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      obtain ⟨a,ha,h1,h2⟩ := recu i (by omega)
      apply le_trans _ (ih (by omega))
      rw [h2,h1,mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ha
      have h' : (w:ℝ) ≤ i := by exact_mod_cast h
      linarith
  have ht : ∑ i ∈ range (n+1), f i = 1 := by
    conv_rhs => rw [← one_pow n (M:=ℝ),show (1:ℝ)=d+(1-d) by ring,add_pow]
    apply sum_congr rfl
    intro i _
    unfold f; ring
  have hh := sum_le_sum (s:=range (n+1)) (fun i hi => hall i (by have := mem_range.mp hi; omega))
  rw [ht,sum_const,card_range,nsmul_eq_mul] at hh
  push_cast at hh; exact hh

lemma condition (e : Bits n) (hn : 0 < n) (F : Bits n → ℝ) (hF : ∀ x, 0 ≤ F x)
    {d : ℝ} (he : (n:ℝ)*d=wt e) (hd : 0 ≤ d) (hu : d ≤ 1) :
    av (fun π => F (move π e)) ≤ ((n:ℝ)+1)* ∑ x, prob d x * F x := by
  let a := av (fun π => F (move π e))
  have hp := peak (wt_bound e) hn he hd hu
  apply le_trans (le_mul_of_one_le_left (show 0 ≤ a from av_nonneg (fun _ => hF _)) hp)
  rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
  let g (x : Bits n) := av (fun π => F (move π x))
  have hx : ∀ x ∈ slice n (wt e), prob d x * g x = prob d e * a := by
    intro x hh
    have hw := (mem_filter.mp hh).2
    have hh' : prob d x = prob d e := by simp [prob,hw]
    rw [hh']
    obtain ⟨σ,hσ⟩ := perm_equal e x hw.symm
    rw [← hσ]
    unfold g a av
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun π => F (move π e))]; rfl
  have hsmall : (n.choose (wt e):ℝ)*prob d e*a = ∑ x ∈ slice n (wt e), prob d x * g x := by
    rw [sum_congr rfl hx,sum_const,slice_card,nsmul_eq_mul,mul_assoc]
  change (n.choose (wt e):ℝ)*prob d e*a ≤ _
  rw [hsmall]
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
    mul_nonneg (prob_nonneg hd hu i) (av_nonneg (fun _ => hF _)))).trans
  simp_rw [← av_mul]
  rw [← av_sum]
  have hh (π : Perm n) : ∑ x, prob d x * F (move π x) = ∑ x, prob d x * F x := by
    let T : Bits n ≃ Bits n := ⟨move π,move π.symm,by intro x;ext;simp [move],by intro x;ext;simp [move]⟩
    apply Fintype.sum_equiv T
    intro x
    have hw : wt (T x) = wt x := by
      unfold wt; simp only [Finset.card_filter]
      exact Equiv.sum_comp π (fun i => if x i ≠ 0 then (1:ℕ) else 0)
    simp only [prob,hw]; rfl
  simp_rw [hh]; exact (av_const _).le
end Projector.Fold
end

/-! ## Checks -/
noncomputable section
namespace Projector.Fold
open Finset
set_option maxHeartbeats 1500000
variable {m b : ℕ}
abbrev N (m b : ℕ) := m+(b+b)
def split (m b : ℕ) : Bits (N m b) ≃ₗ[Bit] Bits m × Bits b × Bits b :=
  (bitSplit m (b+b)).trans (LinearEquiv.prodCongr (LinearEquiv.refl _ _) (bitSplit b b))

def passed (m b : ℕ) (e : Bits (N m b)) := (split m b e).2.1 = (split m b e).2.2
instance instPassed (m b : ℕ) (e : Bits (N m b)) : Decidable (passed m b e) := by
  unfold passed; infer_instance

def small {n : ℕ} (e : Bits n) := if 2*wt e ≤ n then e else e+1

lemma small_wt {n : ℕ} (e : Bits n) : 2*wt (small e) ≤ n := by
  have h : wt e + wt (e+1) = n := by
    simp only [wt,Finset.card_filter,← sum_add_distrib,Pi.add_apply,Pi.one_apply]
    have hl : ∀ x : Bit, (if x ≠ 0 then 1 else 0:ℕ) + (if x+1 ≠ 0 then 1 else 0) = 1 := by decide
    simp_rw [hl]; simp
  unfold small; split <;> omega

lemma pass_small (m b : ℕ) (e : Bits (N m b)) (π : Perm (N m b)) :
    passed m b (move π (small e)) ↔ passed m b (move π e) := by
  have h1 : split m b 1 = (1,1,1) := rfl
  have ha : move π (e+1) = move π e + 1 := rfl
  unfold small; split
  · rfl
  · simp [passed,ha,map_add,h1]

def count (D : Bits m) (x : Bits m) := wt (D*x)
def keepW (D : Bits m) (b : ℕ) (t : ℝ) (e : Bits (N m b)) : ℝ :=
  if passed m b e then t^count D (split m b e).1 else 0

lemma prob_prod {n : ℕ} (d : ℝ) (x : Bits n) :
    prob d x = ∏ i, if x i ≠ 0 then d else 1-d := by
  rw [← prod_filter_mul_prod_filter_not (s:=univ) (p:=fun i => x i ≠ 0)]
  have h := card_filter_add_card_filter_not (s:=univ) (fun i => x i ≠ 0)
  have h1 : (univ.filter (fun i => ¬ x i ≠ 0)).card = n - wt x := by
    rw [card_univ,Fintype.card_fin] at h; unfold wt; omega
  rw [prod_congr (s₂:=univ.filter (fun i => x i ≠ 0)) (g:=fun _ => d) rfl
    (fun i hi => if_pos (mem_filter.mp hi).2)]
  rw [prod_const]; unfold prob wt; congr 1
  · rw [prod_congr (s₂:=univ.filter (fun i => ¬ x i ≠ 0)) (g:=fun _ => 1-d) rfl
      (fun i hi => if_neg (mem_filter.mp hi).2),prod_const,h1]; rfl

lemma prob_append {l n : ℕ} (d : ℝ) (x : Bits l) (y : Bits n) :
    prob d ((bitSplit l n).symm (x,y)) = prob d x * prob d y := by
  change prob d (Fin.append x y) = _
  rw [prob_prod,Fin.prod_univ_add,prob_prod,prob_prod]
  simp

lemma coin (D : Bits m) (d t : ℝ) :
    ∑ x : Bits m, prob d x * t^count D x = (1-d+d*t)^wt D := by
  let g (i : Fin m) (x : Bit) := (if x ≠ 0 then d else 1-d) * (if D i*x ≠ 0 then t else 1)
  have h (x : Bits m) : prob d x * t^count D x = ∏ i, g i (x i) := by
    unfold g; rw [prod_mul_distrib,prob_prod,← prod_filter,prod_const]; rfl
  have hh (i : Fin m) : ∑ y, g i y = if D i ≠ 0 then 1-d+d*t else 1 := by
    rw [show (univ : Finset Bit) = {0,1} by decide]
    rcases binary (D i) with hi|hi <;> simp [g,hi]
  simp_rw [h]
  rw [← Fintype.prod_sum (κ:=fun _ => Bit) g]
  simp_rw [hh]
  rw [← prod_filter,prod_const];rfl

lemma pass_sum (b : ℕ) (d : ℝ) :
    ∑ y : Bits b, prob d y * prob d y = pairPass d ^ b := by
  let g (_i : Fin b) (x : Bit) := (if x ≠ 0 then d else 1-d)^2
  have h (y : Bits b) : prob d y * prob d y = ∏ i, g i (y i) := by
    unfold g; rw [prod_pow,prob_prod,sq]
  have hh (i : Fin b) : ∑ y, g i y = pairPass d := by
    rw [show (univ : Finset Bit) = {0,1} by decide]; simp [g,pairPass]
  simp_rw [h];rw [← Fintype.prod_sum (κ:=fun _ => Bit) g];simp [hh]

lemma keep_sum (b : ℕ) (D : Bits m) (d t : ℝ) :
    ∑ e, prob d e * keepW D b t e = (1-d+d*t)^wt D * pairPass d^b := by
  rw [← Equiv.sum_comp (split m b).symm.toEquiv, Fintype.sum_prod_type,
    ← coin D, ← pass_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single y]
  · simp only [LinearEquiv.coe_toEquiv, keepW,passed,LinearEquiv.apply_symm_apply,if_true]
    change prob d ((bitSplit m (b+b)).symm (x,(bitSplit b b).symm (y,y))) * _ = _
    rw [prob_append,prob_append]; ring
  · intro z _ hz; simp [keepW,passed,Ne.symm hz]
  · simp

lemma av_keep (e : Bits (N m b)) (D : Bits m) (hn : 0 < N m b)
    (t : ℝ) (ht : 0 < t) {d : ℝ} (he : (N m b:ℝ)*d=wt (small e)) (hd : 0 ≤ d) (hu : d ≤ 1) :
    av (fun π => keepW D b t (move π (small e))) ≤
      ((N m b:ℝ)+1)*((1-d+d*t)^wt D * pairPass d ^ b) := by
  rw [← keep_sum]
  exact condition _ hn _ (fun x => by unfold keepW; split <;> positivity) he hd hu
end Projector.Fold
end

/-! ## Omit -/
noncomputable section
namespace Projector.Fold
open Finset Real
set_option maxHeartbeats 1200000
variable {m b : ℕ}
abbrev Err (m b : ℕ) := Bits (N m b)
abbrev Mix (m b : ℕ) := Perm (N m b)
def score (D : Bits m) (e : Err m b) (τ : Mix m b) :=
  count D (split m b (move τ (small e))).1

def lost (D : Bits m) (e f : Err m b) (τ σ : Mix m b) : ℝ :=
  if passed m b (move τ e) ∧ passed m b (move σ f) ∧
      s*wt D < (score D e τ:ℝ)+score D f σ then 1 else 0

lemma miss_lower {m w b : ℕ} (hw : 0 < w) (hb : 3*b=m) : (0.8:ℝ)^b ≤ miss m w := by
  have hh : (0:ℝ) < w := by exact_mod_cast hw
  have ht := tilt_pos (Nat.cast_nonneg (α:=ℝ) m) hh
  have hu : (w:ℝ)*lg (tilt m w) ≤ m := by
    unfold lg;rw [← mul_div_assoc,div_le_iff₀ log2pos]
    have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht) hh.le
    rw [show (w:ℝ)*(tilt m w-1)=2*m/3 by unfold tilt; field_simp;ring] at hl
    nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]
  unfold miss
  rw [← log_le_log_iff (by positivity) (by positivity)]
  apply (div_le_div_iff_of_pos_right log2pos).mp
  change lg _ ≤ lg _
  rw [lg_natpow,show lg (tilt m w ^ (-(s*w:ℝ))) = -(s*w)*lg (tilt m w) by
    unfold lg; rw [log_rpow ht,mul_div_assoc]]
  have hr : 3*(b:ℝ) = m := by exact_mod_cast hb
  unfold s; linarith [mul_le_mul_of_nonneg_left logSmall.2 (Nat.cast_nonneg (α:=ℝ) b)]

lemma dichotomy (D : Bits m) (e : Err m b) (hb : 3*b=m) (hw : 0 < wt D) :
    av (fun τ => keepW D b (tilt m (wt D)) (move τ (small e))) ≤ (N m b:ℝ)+1 ∨
    av (fun τ => keepW D b 1 (move τ (small e))) ≤ ((N m b:ℝ)+1)*miss m (wt D) := by
  have hm := wt_bound D
  have hn : 0 < N m b := by unfold N; omega
  have hn' : (0:ℝ) < N m b := by exact_mod_cast hn
  let d := (wt (small e):ℝ)/N m b
  have hd : 0 ≤ d := by unfold d; positivity
  have he : (N m b:ℝ)*d=wt (small e) := by unfold d; field_simp
  have h2 : 2*(wt (small e):ℝ) ≤ N m b := by exact_mod_cast small_wt e
  have hu : d ≤ 1/2 := by unfold d; rw [div_le_iff₀ hn']; linarith
  by_cases h : d ≤ 0.2
  · left
    apply (av_keep e D hn (tilt m (wt D)) (tilt_pos (by positivity) (by exact_mod_cast hw)) he hd (by linarith)).trans
    exact mul_le_of_le_one_right (by positivity) (tilted_moment hw hm hb hd h)
  · right
    apply (av_keep e D hn 1 one_pos he hd (by linarith)).trans
    rw [mul_one,sub_add_cancel,one_pow,one_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp : pairPass d ≤ 0.8 := by
      unfold pairPass; nlinarith [mul_nonneg (show 0 ≤ d-0.2 by linarith) (show 0 ≤ 0.5-d by linarith)]
    exact (pow_le_pow_left₀ (pair_pos _).le hp _).trans (miss_lower hw hb)

lemma basic (D : Bits m) (e : Err m b) (τ : Mix m b) {t : ℝ} (ht : 0 < t) :
    0 ≤ keepW D b t (move τ (small e)) := by unfold keepW; split <;> positivity

lemma lose_one (D : Bits m) (e f : Err m b) (τ σ : Mix m b) :
    lost D e f τ σ ≤ keepW D b 1 (move τ (small e)) ∧
    lost D e f τ σ ≤ keepW D b 1 (move σ (small f)) := by
  unfold lost keepW
  simp only [pass_small]
  split_ifs <;> simp_all

lemma lose_tilt (D : Bits m) (e f : Err m b) (τ σ : Mix m b) (hw : 0 < wt D) :
    lost D e f τ σ ≤ miss m (wt D) * (keepW D b (tilt m (wt D)) (move τ (small e)) *
        keepW D b (tilt m (wt D)) (move σ (small f))) := by
  have hp : (0:ℝ)<wt D := by exact_mod_cast hw
  have ht := tilt_pos (Nat.cast_nonneg (α:=ℝ) m) hp
  unfold lost; split
  · rename_i h
    simp only [keepW,pass_small,if_pos h.1,if_pos h.2.1]
    unfold miss
    rw [Real.rpow_neg ht.le,le_inv_mul_iff₀ (by positivity),mul_one,← pow_add,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by unfold tilt; exact le_add_of_nonneg_right (by positivity))
    rw [Nat.cast_add];exact h.2.2.le
  · exact mul_nonneg (by unfold miss; positivity) (mul_nonneg (basic _ _ _ ht) (basic _ _ _ ht))

lemma omit_bound (D : Bits m) (e f : Err m b) (hb : 3*b=m) (hw : 0 < wt D) :
   av (fun τ => av (fun σ => lost D e f τ σ)) ≤ ((N m b:ℝ)+1)^2*miss m (wt D) := by
  have hp : (0:ℝ)<wt D := by exact_mod_cast hw
  have ht := tilt_pos (Nat.cast_nonneg (α:=ℝ) m) hp
  have hn : 0 ≤ miss m (wt D) := by unfold miss; positivity
  have hc : ((N m b:ℝ)+1)*miss m (wt D) ≤ ((N m b:ℝ)+1)^2*miss m (wt D) :=
    mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) (N m b)]) hn
  rcases dichotomy D e hb hw with he|he
  · rcases dichotomy D f hb hw with hf|hf
    · apply le_trans (av_mono (fun τ => av_mono (fun σ => lose_tilt D e f τ σ hw)))
      simp_rw [av_mul, av_mul']
      rw [mul_comm _ (miss _ _)]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul he hf (av_nonneg (fun σ => basic _ _ σ ht))
        (by positivity)).trans (sq _).ge) hn
    · apply le_trans (av_mono (fun τ => av_mono (fun σ => (lose_one D e f τ σ).2)))
      rw [av_const]; exact hf.trans hc
  · apply le_trans (av_mono (fun τ => av_mono (fun σ => (lose_one D e f τ σ).1)))
    simp_rw [av_const]; exact he.trans hc
end Projector.Fold
end

/-! ## Prepare -/
noncomputable section
namespace Projector.Fold
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1400000
variable {m b r R : ℕ}

def addr (τ : Mix m b) : Bits m × Bits b →ₗ[Bit] Err m b where
  toFun x := move τ.symm ((split m b).symm (x.1,x.2,x.2))
  map_add' x y := by
    change move _ ((split m b).symm ((x.1,x.2,x.2)+(y.1,y.2,y.2))) = _
    rw [map_add];rfl
  map_smul' c x := by
    change move _ ((split m b).symm (c • (x.1,x.2,x.2))) = _
    rw [map_smul]; rfl

def adjust (y : Bits b) := ∏ i, iph 3 (y i)
def divi (m b : ℕ) := (Fintype.card (Bits b):ℂ)*normBell (N m b)
def filterT (τ : Mix m b) (v : Err m b → ℂ) (x : Bits m) :=
  (divi m b)⁻¹ * ∑ y, adjust y * v (addr τ (x,y))

lemma rank_filter (τ : Mix m b) {v : Err m b → ℂ} (hv : Span v R) :
    Span (filterT τ v) R := by
  have hr : Ray (fun p : Bits m × Bits b => adjust p.2) := by
    apply ray_prod univ (fun i (p : Bits m × Bits b) => iph 3 (p.2 i))
    intro i
    exact ray_linear (phase_bit 3) ((LinearMap.proj i).comp (LinearMap.snd Bit (Bits m) (Bits b)))
  have hh := hv.pull (addr τ) 0
  simp only [add_zero] at hh
  exact ((hh.phase hr).sum_bits).scale _

lemma append_phase {l n : ℕ} (x : Bits l) (y : Bits n) :
    Grouped.phaseT ((bitSplit l n).symm (x,y)) = Grouped.phaseT x * Grouped.phaseT y := by
  change Grouped.phaseT (Fin.append x y) = _
  unfold Grouped.phaseT
  rw [Fin.prod_univ_add]; simp
lemma append_dot {l n : ℕ} (x a : Bits l) (y c : Bits n) :
    dot ((bitSplit l n).symm (x,y)) ((bitSplit l n).symm (a,c)) = dot x a + dot y c := by
  change dot (Fin.append x y) (Fin.append a c) = _
  unfold dot
  rw [Fin.sum_univ_add];simp

lemma phase_addr (τ : Mix m b) (x : Bits m) (y : Bits b) :
    adjust y * Grouped.phaseT (addr τ (x,y)) = Grouped.phaseT x := by
  have he : Grouped.phaseT (addr τ (x,y)) = Grouped.phaseT
      ((bitSplit m (b+b)).symm (x,(bitSplit b b).symm (y,y))) :=
    Equiv.prod_comp τ.symm (fun i => ζ^(((split m b).symm (x,y,y)) i).val)
  have hi (a : Bit) : iph 3 a * (ζ^a.val * ζ^a.val) = 1 := by
    rcases binary a with rfl|rfl
    · simp [iph_zero]
    · rw [iph_three,show (1:Bit).val=1 by decide,pow_one,← sq,zeta2,neg_mul,← sq,Complex.I_sq,neg_neg]
  have h : adjust y * (Grouped.phaseT y * Grouped.phaseT y) = 1 := by
    simp only [adjust,Grouped.phaseT,← prod_mul_distrib,hi,prod_const_one]
  rw [he,append_phase,append_phase,mul_left_comm,h,mul_one]

lemma addr_dot (τ : Mix m b) (x : Bits m) (y : Bits b) (e : Err m b) :
    dot (addr τ (x,y)) e = dot x (split m b (move τ e)).1 +
       (dot y (split m b (move τ e)).2.1 + dot y (split m b (move τ e)).2.2) := by
  have h : dot (addr τ (x,y)) e = dot ((split m b).symm (x,y,y)) (move τ e) := by
    unfold dot
    apply Fintype.sum_equiv τ.symm
    intro i
    simp [addr,move]
  rw [h]
  generalize move τ e = w
  obtain ⟨⟨u,a,c⟩,rfl⟩ := (split m b).symm.surjective w
  rw [LinearEquiv.apply_symm_apply]
  change dot ((bitSplit m (b+b)).symm (x,(bitSplit b b).symm (y,y)))
    ((bitSplit m (b+b)).symm (u,(bitSplit b b).symm (a,c))) = _
  rw [append_dot,append_dot]

def atom (τ : Mix m b) (e : Err m b) (x : Bits m) :=
  if passed m b (move τ e) then
    sign (dot x (split m b (move τ e)).1)*Grouped.phaseT x else 0

lemma action (τ : Mix m b) (e : Err m b) (x : Bits m) :
    filterT τ (Grouped.fault e) x = atom τ e x := by
  let a := split m b (move τ e)
  have he (y : Bits b) :
      adjust y * Grouped.fault e (addr τ (x,y)) =
      (sign (dot x a.1)*Grouped.phaseT x)*normBell (N m b) *
        (sign (dot y a.2.1) * sign (dot y a.2.2)) := by
    rw [Grouped.fault,addr_dot,Grouped.target,sign_add,sign_add]
    rw [← phase_addr τ x y]
    unfold a; ring
  have hn : divi m b ≠ 0 := by
    unfold divi normBell; exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
  unfold filterT atom passed
  simp_rw [he]
  rw [← mul_sum,ortho]
  unfold a
  split
  · apply mul_left_cancel₀ hn
    rw [mul_inv_cancel_left₀ hn]; unfold divi; ring
  · simp

def single (v : Err m b → ℂ) (τ : Mix m b) (u : Err m b) (x : Bits m) :=
  filterT τ (Grouped.twirlInput v u) x
lemma expansion (v : Err m b → ℂ) (τ : Mix m b) (u : Err m b) (x : Bits m) :
    single v τ u x = ∑ e, sign (dot u e) * (Grouped.coeffs v e * atom τ e x) := by
  have h (p : Err m b) : Grouped.twirlInput v u p =
      ∑ e, sign (dot u e)*(Grouped.coeffs v e*Grouped.fault e p) := by
    simp_rw [mul_left_comm (sign _) (Grouped.coeffs v _),← Grouped.twirl_fault]
    unfold Grouped.twirlInput
    conv_lhs => rw [Grouped.expand_fault v (p+u),mul_sum]
    apply sum_congr rfl; intros; ring
  unfold single filterT
  simp_rw [h,← action,filterT,mul_sum]
  rw [sum_comm];apply sum_congr rfl;intro i _
  apply sum_congr rfl; intros; ring
end Projector.Fold
end

/-! ## Labels -/
noncomputable section
namespace Projector.Fold
open Finset
set_option maxHeartbeats 1800000
variable {m b : ℕ}

def smallBall (D : Bits m) := univ.filter fun x : Bits m => D*x = x ∧ (wt x:ℝ) ≤ s*wt D
def twoBalls (D : Bits m) := smallBall D ∪ (smallBall D).image (fun x => x+D)

lemma coins (D : Bits m) :
    ∑ x : Bits m, (if D*x=x then (1/17:ℝ)^wt x else 0) = (18/17:ℝ)^wt D := by
  let g (i : Fin m) (x : Bit) : ℝ := if D i*x = x then (if x ≠ 0 then 1/17 else 1) else 0
  have he (x : Bits m) : (if D*x=x then (1/17:ℝ)^wt x else 0) = ∏ i, g i (x i) := by
    split
    · rename_i h
      have h1 (i : Fin m) : D i*x i = x i := congrFun h i
      simp only [g,h1,if_true]
      rw [← prod_filter,prod_const];rfl
    · rename_i h; obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ i) (by exact if_neg hi)).symm
  have hh (i : Fin m) : ∑ y, g i y = if D i ≠ 0 then 18/17 else 1 := by
    rw [show (univ : Finset Bit)={0,1} by decide]
    rcases binary (D i) with hi|hi <;> norm_num [g,hi]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ:=fun _ => Bit) g]
  simp_rw [hh]; rw [← prod_filter,prod_const];rfl

lemma bits_price : lg (18/17) + s*lg 17 ≤ 0.30975 := by
  have h1 : Real.log (18/17) ≤ 0.05716 := by
    apply upLog (by norm_num)
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.05716) 5
    norm_num [sum_range_succ,Nat.factorial] at h; linarith
  have h2 : Real.log (17/16) ≤ 0.06063 := by
    apply upLog (by norm_num)
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.06063) 5
    norm_num [sum_range_succ,Nat.factorial] at h; linarith
  have hl : lg 17 = lg (17/16) + 4 := by
    have h := lg_mul (by norm_num : (0:ℝ)<17/16) (by norm_num : (0:ℝ)<2^(4:ℕ))
    rw [lg_pow] at h; norm_num at h; exact h
  rw [hl]
  unfold lg s
  have h := log2pos
  field_simp
  linarith [Real.log_two_gt_d9]

lemma labels_count (D : Bits m) :
    ((twoBalls D).card:ℝ) ≤ 2*(2:ℝ)^(0.30975*(wt D:ℝ)) := by
  have hs : ((smallBall D).card:ℝ) ≤ (18/17:ℝ)^wt D * (17:ℝ)^(s*wt D) := by
    rw [← coins D,sum_mul]
    have hh : ((smallBall D).card:ℝ) = ∑ _ ∈ smallBall D,(1:ℝ) := by simp
    rw [hh]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (smallBall D))
      (fun i _ _ => mul_nonneg (ite_nonneg (by positivity) le_rfl) (by positivity)))
    apply sum_le_sum
    intro i hi
    obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
    rw [if_pos h1,one_div,inv_pow,le_inv_mul_iff₀ (by positivity),mul_one,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  have hk : ((twoBalls D).card:ℝ) ≤ 2*(smallBall D).card := by
    norm_cast
    unfold twoBalls
    exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)
  apply hk.trans; apply mul_le_mul_of_nonneg_left _ (by norm_num); apply hs.trans
  rw [← lg_le_iff (by positivity),lg_mul (by positivity) (by positivity),lg_natpow]
  have hw : lg ((17:ℝ)^(s*wt D)) = (s*wt D)*lg 17 := by
    unfold lg;rw [Real.log_rpow (by norm_num),mul_div_assoc]
  rw [hw]
  linarith [mul_le_mul_of_nonneg_right bits_price (Nat.cast_nonneg (α:=ℝ) (wt D))]

def headE (τ : Mix m b) (e : Err m b) := (split m b (move τ e)).1
lemma head_small (τ : Mix m b) (e : Err m b) :
    headE τ e = headE τ (small e) ∨ headE τ e = headE τ (small e)+1 := by
  unfold small; split
  · exact Or.inl rfl
  · right
    have he : headE τ (e+1) = headE τ e + 1 := by
      unfold headE; rw [show move τ (e+1) = move τ e+1 from rfl,map_add];rfl
    rw [he,add_assoc,bits_add,add_zero]
lemma mask_add (D x y : Bits m) : wt (D*(x+y)) ≤ count D x + count D y := by
  rw [mul_add]
  unfold count wt
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp at *
  by_contra! h; apply hi; by_cases hz : D i = 0
  · simp [hz]
  · simp [h.1 hz,h.2 hz]

lemma keep_label (D : Bits m) (e f : Err m b) (τ σ : Mix m b)
    (h : (score D e τ:ℝ)+score D f σ ≤ s*wt D) :
    D*(headE τ e + headE σ f) ∈ twoBalls D := by
  let x := headE τ (small e)
  let y := headE σ (small f)
  have hh : D*(x+y) ∈ smallBall D := by
    refine mem_filter.mpr ⟨mem_univ _,?_,(Nat.cast_le.mpr (mask_add D x y)).trans ?_⟩
    · rw [← mul_assoc,show D*D=D by ext i;exact (by decide : ∀ z : Bit, z*z=z) _]
    · rw [Nat.cast_add]; exact h
  have h1 : D*(x+y) ∈ twoBalls D := mem_union_left _ hh
  have h2 : D*(x+y)+D ∈ twoBalls D := mem_union_right _ (mem_image_of_mem _ hh)
  rcases head_small τ e with he|he <;> rcases head_small σ f with hf|hf <;> rw [he,hf]
  · exact h1
  · rw [← add_assoc,mul_add,mul_one];exact h2
  · rw [add_right_comm,mul_add,mul_one];exact h2
  · rw [add_add_add_comm,bits_add,add_zero];exact h1
end Projector.Fold
end

/-! ## Blocks -/
noncomputable section
namespace Projector.Fold
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1700000
variable {m b r : ℕ}

abbrev Tri (m r : ℕ) := Bits r × Bits m → ℂ
abbrev Rect (m r : ℕ) := Bits r → Bits r → Bits m → ℂ
def Iden (m r : ℕ) : Rect m r := fun d _ _ => if d=0 then 1 else 0
def join (F H : Tri m r) : Rect m r := fun d a x => F (a,x)*conj (H (a+d,x))
def src (G : Code r m) (v : Err m b → ℂ) (τ : Mix m b) (u : Err m b) : Tri m r :=
   fun p => single v τ u (p.2+G p.1)
lemma src_span {R : ℕ} (G : Code r m) {v : Err m b → ℂ} (hv : Span v R) (τ : Mix m b)
    (u : Err m b) : Span (src G v τ u) R := by
  let L := (LinearMap.snd Bit (Bits r) (Bits m)) + G.comp (LinearMap.fst Bit (Bits r) (Bits m))
  have h := (rank_filter τ (Grouped.twirl_span hv u)).pull L 0
  simp only [add_zero] at h
  exact h

def blockTerm (G : Code r m) (v : Err m b → ℂ) (τ σ : Mix m b)
    (d a : Bits r) (x : Bits m) (e f : Err m b) :=
  (Grouped.coeffs v e * atom τ e (x+G a)) * conj (Grouped.coeffs v f * atom σ f (x+G (a+d)))

def signedSum {n : ℕ} (u t : Bits n) (W : Bits n → Bits n → ℂ) :=
   ∑ e, sign (dot u e) * ∑ f, sign (dot t f) * W e f

lemma join_eq (G : Code r m) (v : Err m b → ℂ) (τ σ : Mix m b) (u t : Err m b)
    (d a : Bits r) (x : Bits m) :
    join (src G v τ u) (src G v σ t) d a x = signedSum u t (blockTerm G v τ σ d a x) := by
  simp only [join,src,expansion,map_sum,map_mul,← Complex.star_def,sign_star,signedSum,blockTerm]
  rw [sum_mul];apply sum_congr rfl;intro e _
  rw [mul_sum,mul_sum]; apply sum_congr rfl;intro f _
  ring

def resid (G : Code r m) (v : Err m b → ℂ) (τ σ : Mix m b)
    (d a : Bits r) (x : Bits m) (e f : Err m b) :=
  if d=0 then (if e=0 ∧ f=0 then 0 else blockTerm G v τ σ d a x e f)
  else if s*wt (G d) < (score (G d) e τ:ℝ)+score (G d) f σ then blockTerm G v τ σ d a x e f else 0

def err (G : Code r m) (v : Err m b → ℂ) (τ σ : Mix m b) (u t : Err m b) : Rect m r :=
  fun d a x => signedSum u t (resid G v τ σ d a x)
def corr (G : Code r m) (v : Err m b → ℂ) (τ σ : Mix m b) (u t : Err m b) : Rect m r :=
  join (src G v τ u) (src G v σ t) - err G v τ σ u t - Iden m r

def near (v : Bits m → ℂ) := Grouped.coeffs v 0 = 1 ∧ sqNorm v ≤ 1.01

lemma atom_zero (τ : Mix m b) (x : Bits m) : atom τ 0 x = Grouped.phaseT x := by
  simp [atom,passed,show move τ 0=0 from rfl,dot,sign]
lemma corr_zero (G : Code r m) {v : Err m b → ℂ} (hv : near v)
    (τ σ : Mix m b) (u t : Err m b) (a : Bits r) (x : Bits m) :
    corr G v τ σ u t 0 a x = 0 := by
  have h : blockTerm G v τ σ 0 a x 0 0 = 1 := by
    simp [blockTerm,hv.1,atom_zero,Grouped.cancel_ph]
  simp only [corr,Pi.sub_apply,join_eq,err,signedSum,Iden,if_true,sub_eq_zero]
  rw [← sum_sub_distrib]
  have he (e : Err m b) : sign (dot u e) * (∑ f, sign (dot t f) * blockTerm G v τ σ 0 a x e f) -
      sign (dot u e) * (∑ f, sign (dot t f) * resid G v τ σ 0 a x e f) = if e=0 then 1 else 0 := by
    rw [← mul_sub,← sum_sub_distrib]
    by_cases hh : e=0
    · subst e
      rw [sum_eq_single (0:Err m b)]
      · simp [resid,h,dot,sign]
      · intro f _ hf; simp [resid,hf]
      · simp
    · simp [resid,hh]
  simp_rw [he];simp

def direction (G : Code r m) (d a : Bits r) (x : Bits m) :=
   Grouped.phaseT (x+G a)*conj (Grouped.phaseT (x+G (a+d)))

def Supported (G : Code r m) (d : Bits r) (L : Finset (Bits m)) (B : Bits r → Bits m → ℂ) :=
   ∃ (I : Type) (_ : Fintype I) (freq : I → Bits m) (c : Bits r → I → ℂ),
     (∀ i, G d * freq i ∈ L) ∧
       (∀ a x, B a x = direction G d a x * ∑ i, c a i * sign (dot x (freq i)))

lemma corr_block (G : Code r m) (v : Err m b → ℂ) (τ σ : Mix m b)
    (u t : Err m b) (d : Bits r) (hd : d ≠ 0) :
    Supported G d (twoBalls (G d)) (corr G v τ σ u t d) := by
  let freq (e f : Err m b) := headE τ e + headE σ f
  let coeff (a : Bits r) (e f : Err m b) :=
    sign (dot u e)*sign (dot t f)*Grouped.coeffs v e*conj (Grouped.coeffs v f)*
    sign (dot (G a) (headE τ e))*sign (dot (G (a+d)) (headE σ f))
  let ok (e f : Err m b) := passed m b (move τ e) ∧ passed m b (move σ f) ∧
     (score (G d) e τ:ℝ)+score (G d) f σ ≤ s*wt (G d)
  classical
  let fr (p : Err m b × Err m b) := if ok p.1 p.2 then freq p.1 p.2 else 0
  let c (a : Bits r) (p : Err m b × Err m b) := if ok p.1 p.2 then coeff a p.1 p.2 else 0
  refine ⟨_,inferInstance,fr,c,?_,?_⟩
  · rintro ⟨e,f⟩
    dsimp only [fr]
    split
    · rename_i h; exact keep_label _ _ _ _ _ h.2.2
    · rw [mul_zero]; apply mem_union_left
      simp [smallBall,wt,s]; positivity
  intro a x
  simp only [corr,Pi.sub_apply,join_eq,err,signedSum,Iden,if_neg hd,sub_zero]
  rw [← sum_sub_distrib,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [← mul_sub,← sum_sub_distrib,mul_sum,mul_sum]
  apply sum_congr rfl;intro f _
  by_cases h : ok e f
  · have h1 := h.1
    have h2 := h.2.1
    have h3 := not_lt.mpr h.2.2
    have he : sign (dot x (freq e f)) =
        sign (dot x (headE τ e))*sign (dot x (headE σ f)) := by
      unfold freq;rw [dot_comm,dot_add,sign_add,dot_comm _ x,dot_comm (headE σ f)]
    simp only [resid,if_neg hd,if_neg h3,c,fr,if_pos h,he,coeff,direction,blockTerm,
      atom,if_pos h1,if_pos h2,headE,dot_add,sign_add,map_mul,← Complex.star_def,sign_star]
    ring
  · simp only [c,if_neg h,zero_mul,mul_zero,resid,if_neg hd]
    by_cases h1 : passed m b (move τ e)
    · by_cases h2 : passed m b (move σ f)
      · have h3 : s*wt (G d) < (score (G d) e τ:ℝ)+score (G d) f σ :=
          lt_of_not_ge (fun h3 => h ⟨h1,h2,h3⟩)
        simp [h3]
      · simp [blockTerm,atom,h2]
    · simp [blockTerm,atom,h1]
end Projector.Fold
end

/-! ## Variance -/
noncomputable section
namespace Projector.Fold
open Finset
set_option maxHeartbeats 1800000
variable {m b r n : ℕ}

lemma av_comm {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    av (fun i => av (fun j => f i j)) = av (fun j => av (fun i => f i j)) := by
  unfold av; simp only [← Finset.sum_div]; rw [sum_comm,div_right_comm]
lemma twirl_av (v : Bits n → ℂ) :
    av (fun b => Complex.normSq (∑ e, sign (dot b e)*v e)) = ∑ e, Complex.normSq (v e) := by
  rw [av,twirl_entry,mul_div_cancel_left₀ _ (by positivity)]
lemma double_av (W : Bits n → Bits n → ℂ) :
    av (fun u => av (fun t => Complex.normSq (signedSum u t W))) =
      ∑ e, ∑ f, Complex.normSq (W e f) := by
  rw [av_comm];unfold signedSum
  have he (t : Bits n) := twirl_av (fun e => ∑ f, sign (dot t f)*W e f)
  simp_rw [he];rw [av_sum];exact sum_congr rfl (fun e _ => twirl_av _)

def sizeW (v : Bits n → ℂ) (e : Bits n) := Complex.normSq (Grouped.coeffs v e)
lemma sizeW_nonneg (v : Bits n → ℂ) (e : Bits n) : 0 ≤ sizeW v e := Complex.normSq_nonneg _
lemma atom_size (τ : Mix m b) (e : Err m b) (x : Bits m) :
    Complex.normSq (atom τ e x) = if passed m b (move τ e) then 1 else 0 := by
  unfold atom;split
  · rw [Complex.normSq_mul,Grouped.unit_ph,mul_one];unfold sign;split <;> norm_num
  · simp
lemma term_size (G : Code r m) (v : Err m b → ℂ) (τ σ : Mix m b)
    (d a : Bits r) (x : Bits m) (e f : Err m b) :
    Complex.normSq (blockTerm G v τ σ d a x e f) =
      if passed m b (move τ e) ∧ passed m b (move σ f) then sizeW v e * sizeW v f else 0 := by
  simp only [blockTerm,Complex.normSq_mul,Complex.normSq_conj,atom_size,sizeW]
  split_ifs <;> simp_all
lemma sum_size (v : Bits n → ℂ) :
    ∑ e, ∑ f, sizeW v e * sizeW v f = (sqNorm v)^2 := by
  simp_rw [← mul_sum,← sum_mul]; unfold sizeW; rw [Grouped.coeffs_norm,sq]
lemma zero_var (G : Code r m) {v : Err m b → ℂ} (hv : near v)
    (τ σ : Mix m b) (a : Bits r) (x : Bits m) :
    (∑ e, ∑ f, Complex.normSq (resid G v τ σ 0 a x e f)) ≤ 0.0201 := by
  have he : (∑ e, ∑ f, Complex.normSq (resid G v τ σ 0 a x e f)) ≤
      ∑ e, ∑ f, (sizeW v e * sizeW v f - if e=0 ∧ f=0 then 1 else 0) := by
    apply sum_le_sum;intro e _
    apply sum_le_sum;intro f _
    simp only [resid,if_true]
    split
    · rename_i h; simp [h.1,h.2,sizeW,hv.1]
    · rw [term_size,sub_zero]
      split; exact le_rfl; exact mul_nonneg (sizeW_nonneg _ _) (sizeW_nonneg _ _)
  simp only [sum_sub_distrib,sum_size] at he
  have h : (∑ e : Err m b, ∑ f : Err m b, if e=0 ∧ f=0 then (1:ℝ) else 0) = 1 := by
    simp [ite_and]
  rw [h] at he
  nlinarith [hv.2,norm_nonneg' v]

lemma other_var (G : Code r m) {v : Err m b → ℂ} (hv : near v) (hb : 3*b=m)
    (d a : Bits r) (x : Bits m) (hd : d ≠ 0) (hw : 0 < wt (G d)) :
    av (fun τ => av (fun σ => ∑ e, ∑ f, Complex.normSq (resid G v τ σ d a x e f))) ≤
       2* ((N m b:ℝ)+1)^2 * miss m (wt (G d)) := by
  have he (τ σ : Mix m b) (e f : Err m b) : Complex.normSq (resid G v τ σ d a x e f) =
      (sizeW v e * sizeW v f)*lost (G d) e f τ σ := by
    simp only [resid,if_neg hd,lost]
    split_ifs <;> simp_all [term_size]
  let c := ((N m b:ℝ)+1)^2 * miss m (wt (G d))
  simp_rw [he,av_sum,av_mul]
  apply le_trans (b := ∑ e, ∑ f, (sizeW v e*sizeW v f)*c)
  · apply sum_le_sum; intro e _
    apply sum_le_sum; intro f _
    exact mul_le_mul_of_nonneg_left (omit_bound _ _ _ hb hw)
      (mul_nonneg (sizeW_nonneg _ _) (sizeW_nonneg _ _))
  simp_rw [← sum_mul, sum_size]
  rw [mul_assoc (2:ℝ)]
  have hh := tilt_pos (Nat.cast_nonneg (α:=ℝ) m) (by exact_mod_cast hw : (0:ℝ)<wt (G d))
  exact mul_le_mul_of_nonneg_right (by nlinarith [hv.2,norm_nonneg' v] : sqNorm v ^ 2 ≤ 2)
    (by unfold c miss; positivity)

def rel (X : Rect m r) := ∑ d, av (fun a => av (fun x => Complex.normSq (X d a x)))

lemma sum_av {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (f : I → J → ℝ) : av (fun i => ∑ j, f i j) = ∑ j, av (fun i => f i j) := av_sum f _

lemma residual_mean (G : Code r m) {v : Err m b → ℂ} (hv : near v)
    (hb : 3*b=m) (hw : ∀ d, d ≠ 0 → 0 < wt (G d)) :
    av (fun τ => av (fun σ => av (fun u => av (fun t => rel (err G v τ σ u t))))) ≤
       2*((N m b:ℝ)+1)^2 * (∑ d ∈ univ.erase (0 : Bits r), miss m (wt (G d))) + 0.0201 := by
  unfold rel
  simp_rw [sum_av]
  rw [← sum_erase_add _ _ (mem_univ (0:Bits r)),mul_sum]
  have reorder (d : Bits r) :
      av (fun τ => av (fun σ => av (fun u => av (fun t =>
        av (fun a => av (fun x => Complex.normSq (err G v τ σ u t d a x))))))) =
      av (fun a => av (fun x => av (fun τ => av (fun σ =>
        ∑ e, ∑ f, Complex.normSq (resid G v τ σ d a x e f))))) := by
    have swap {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : I → J → K → ℝ) :
        av (fun i => av (fun j => av (fun k => f i j k))) =
        av (fun j => av (fun k => av (fun i => f i j k))) := by
      rw [av_comm];simp_rw [fun j => av_comm (fun i k => f i j k)]
    simp_rw [fun τ σ u => swap (fun t a x => Complex.normSq (err G v τ σ u t d a x)),
      fun τ σ => swap (fun u a x => av (fun t => Complex.normSq (err G v τ σ u t d a x)))]
    unfold err
    simp_rw [double_av]
    let F := fun τ σ a x => ∑ e, ∑ f, Complex.normSq (resid G v τ σ d a x e f)
    exact (congrArg (av (I:=Mix m b)) (funext (fun τ => swap (F τ)))).trans (swap (fun τ a x => av (fun σ => F τ σ a x)))
  apply add_le_add
  · apply sum_le_sum;intro d hd
    rw [reorder]
    apply le_trans _ (av_const (I:=Bits r) _).le
    apply av_mono;intro a
    apply le_trans _ (av_const (I:=Bits m) _).le
    apply av_mono; intro x
    exact other_var G hv hb d a x (mem_erase.mp hd).1 (hw _ (mem_erase.mp hd).1)
  · rw [reorder]
    have hle {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (h : ∀ i, f i ≤ 0.0201) :
        av f ≤ 0.0201 := (av_mono h).trans (av_const _).le
    iterate 4 (apply hle;intro)
    exact zero_var G hv _ _ _ _
end Projector.Fold
end

/-! ## Parity -/
noncomputable section
namespace Projector.Fold
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
variable {m r : ℕ}

def dropAt (i : Fin m) : Bits m →ₗ[Bit] Bits m where
  toFun x j := if j=i then 0 else x j
  map_add' x y := by funext j; by_cases hj : j=i <;> simp [hj]
  map_smul' c x := by funext j; by_cases hj : j=i <;> simp [hj]

lemma wt_drop (i : Fin m) (x : Bits m) (h : x i ≠ 0) : wt (dropAt i x)+1=wt x := by
  have he : univ.filter (fun j => dropAt i x j ≠ 0) =
      (univ.filter (fun j => x j ≠ 0)).erase i := by
    ext j;by_cases hj : j=i <;> simp [dropAt,hj]
  unfold wt
  rw [he,card_erase_add_one (by simp [h])]

def ratioAt (G : Code r m) (d a : Bits r) (i : Fin m) (b : Bit) :=
  ζ ^ (b + G a i).val * conj (ζ ^ (b + G (a+d) i).val)

lemma drop_ratio (G : Code r m) (d a : Bits r) (i : Fin m) (x : Bits m) :
    direction G d a x = direction ((dropAt i).comp G) d a x * ratioAt G d a i (x i) := by
  have he : ∀ H : Code r m, direction H d a x = ∏ j, ratioAt H d a j (x j) := by
    intro H
    simp only [direction,Grouped.phaseT,map_prod,← prod_mul_distrib,Pi.add_apply,ratioAt]
  rw [he,he,← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ
    (fun j => ratioAt ((dropAt i).comp G) d a j (x j)) (mem_univ i)]
  have hc : ratioAt ((dropAt i).comp G) d a i (x i) = 1 := by
    simp [ratioAt,dropAt]
    rw [← map_pow,Complex.mul_conj,map_pow,Grouped.unit_z];simp
  rw [hc,mul_one]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [ratioAt, dropAt, (mem_erase.mp hj).1]

def bump (i : Fin m) (e : Bits m) (b : Bool) :=
  if b then e + Pi.single i (1:Bit) else e

lemma bump_sign (i : Fin m) (e x : Bits m) :
    sign (dot x (bump i e true)) = sign (dot x e)*sign (x i) := by
  have he : dot (Pi.single i (1:Bit)) x = x i := by
    simp [dot,Pi.single_apply]
  rw [dot_comm x, bump, if_pos rfl, dot_add, sign_add, he, dot_comm e x]

lemma drop_freq (i : Fin m) (y e : Bits m) (b : Bool) :
    (dropAt i y)*(bump i e b) = dropAt i (y*e) := by
  funext j
  by_cases h : j=i
  · simp [dropAt,h]
  · cases b <;> simp [dropAt,bump,h]

def hat1 (g : Bit → ℂ) (b : Bool) := if b then (g 0-g 1)/2 else (g 0+g 1)/2

lemma hat_inv (g : Bit → ℂ) (z : Bit) : hat1 g false + hat1 g true*sign z = g z := by
  rcases binary z with rfl|rfl <;> norm_num [sign,hat1] <;> ring

lemma even_support (G : Code r m) (d : Bits r) (L : Finset (Bits m)) (B : Bits r → Bits m → ℂ)
    (hs : Supported G d L B) (i : Fin m) :
    Supported ((dropAt i).comp G) d (L.image (dropAt i)) B := by
  obtain ⟨I,hI,f,c,hf,hc⟩ := hs
  refine ⟨I × Bool, inferInstance, fun p => bump i (f p.1) p.2,
    fun a p => c a p.1 * hat1 (ratioAt G d a i) p.2, ?_, ?_⟩
  · intro p
    simp only [LinearMap.comp_apply, drop_freq]
    exact mem_image_of_mem _ (hf p.1)
  · intro a x
    rw [hc, drop_ratio G d a i x, Fintype.sum_prod_type,mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [Fintype.sum_bool,bump_sign,show bump i (f j) false = f j from rfl]
    linear_combination -c a j * sign (dot x (f j)) * (hat_inv (ratioAt G d a i) (x i))

end Projector.Fold
end

/-! ## Geometry -/
noncomputable section
namespace Projector.Fold
open Finset
set_option maxHeartbeats 1300000

def base (m r : ℕ) := 2*((m:ℝ)+r)
def atBlock {m r : ℕ} (d : Bits r) (B : Bits r → Bits m → ℂ) : Rect m r :=
  fun k a x => if k=d then B a x else 0

/-- Geometric inputs on arrays written in the common eigenbasis of the doubled
Majorana operators. Rectangles have coordinates (row difference, row, eigenlabel).
Triangles and inner rectangles use exponential prices. The outer rectangle
uses logarithmic costs. The sparse-block inequality is a separate network
estimate and is not supplied by the earlier projector formalization. -/
structure Geometry (m r : ℕ) where
  H : Rect m r → ℝ
  P : Tri m r → ℝ
  Q : Rect m r → ℝ
  zero : H 0 = 0
  ppos : ∀ X, X ≠ 0 → 0 < P X
  qpos : ∀ X, X ≠ 0 → 0 < Q X
  fold : ∀ X Y, X-Y ≠ 0 → H (X-Y) ≤ max (H X) (H Y) + 2.8
  psub : ∀ {I : Type} [Fintype I] (F : I → Tri m r), P (∑ i, F i) ≤ ∑ i, P (F i)
  qsub : ∀ {I : Type} (J : Finset I) (F : I → Rect m r), Q (∑ i ∈ J, F i) ≤ ∑ i ∈ J, Q (F i)
  /-- Tripartite stabilizer normal form after copying the label and a basis Clifford. -/
  ray : ∀ X, Ray X → P X ≤ (2:ℝ)^(((m:ℝ)+0.575*r)/1.575)
  /-- Contraction at O followed by transport from the v rectangle. -/
  glue : ∀ X Y, join X Y ≠ 0 → H (join X Y) ≤
    scale*1.575*(lg (P X)+lg (P Y)) + base m r * wire 0.575
  /-- Pauli network on one difference, with arbitrary Fourier coefficients.
  No condition on the input state or on the weight distribution of the code. -/
  evenBlock : ∀ (G : Code r m) d (L : Finset (Bits m)) (B : Bits r → Bits m → ℂ),
    Even (wt (G d)) → L.Nonempty → Supported G d L B →
    Q (atBlock d B) ≤ (2:ℝ)^((base m r - 2*(1-Real.sqrt 0.4)*(wt (G d):ℝ) +
      1.2*lg L.card + 4)/2.8)
  move : ∀ X, X ≠ 0 → H X ≤ scale*2.8*lg (Q X) + base m r * wire 0.8
  /-- Planar correlation against the identity. The second hypothesis expresses
  a lower bound c on the real Frobenius cosine by polarization. -/
  correlate : ∀ X, X ≠ 0 → ∀ c : ℝ, 0 < c →
    2*c*Real.sqrt (rel X) ≤ 1 + rel X - rel (X - Iden m r) →
    base m r + 5.6*lg c ≤ H X

variable {m r b R : ℕ}

lemma Geometry.compare (g : Geometry m r) (X : Rect m r) (hx : rel (X - Iden m r) ≤ 0.03) :
    base m r - 6 ≤ g.H X := by
  have hn : X ≠ 0 := by
    intro he
    rw [he,zero_sub] at hx
    have hi : rel (-Iden m r) = 1 := by
      unfold rel
      rw [sum_eq_single (0:Bits r)]
      · simp [Iden,av_const]
      · intro d _ hd; simp [Iden,hd,av_const]
      · simp
    linarith
  have hu : 0 ≤ rel X := by
    unfold rel
    exact sum_nonneg (fun _ _ => av_nonneg (fun _ => av_nonneg (fun _ => Complex.normSq_nonneg _)))
  have hl : lg (1/2) = -1 := by
    simp only [lg,one_div,Real.log_inv,neg_div,div_self log2pos.ne']
  have h := g.correlate X hn (1/2) (by norm_num) (by
    nlinarith [Real.sq_sqrt hu, sq_nonneg (Real.sqrt (rel X)-1/2)])
  linarith

/-- One coordinate can be dropped by expanding its phase ratio into two
characters. The mask no longer sees this coordinate, so the label count
cannot increase. Only even masks are required from the network input. -/
lemma Geometry.block (g : Geometry m r) (G : Code r m) (d : Bits r)
    (L : Finset (Bits m)) (B : Bits r → Bits m → ℂ) (hne : L.Nonempty)
    (hs : Supported G d L B) :
    g.Q (atBlock d B) ≤ (2:ℝ)^((base m r - 2*(1-Real.sqrt 0.4)*(wt (G d):ℝ) +
      1.2*lg L.card + 20)/2.8) := by
  by_cases h : Even (wt (G d))
  · apply (g.evenBlock G d L B h hne hs).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ring_nf;linarith
  have hp : 0 < wt (G d) := by rw [Nat.even_iff] at h; omega
  obtain ⟨i,hi⟩ := card_pos.mp hp
  have hw := wt_drop i (G d) (mem_filter.mp hi).2
  have he : Even (wt (((dropAt i).comp G) d)) := by
    rw [LinearMap.comp_apply,Nat.even_iff]
    rw [Nat.even_iff] at h
    omega
  have hl := hne.image (dropAt i)
  apply (g.evenBlock _ _ _ _ he hl (even_support G d L B hs i)).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hc : lg ((L.image (dropAt i)).card:ℝ) ≤ lg L.card :=
    lg_mono (by exact_mod_cast hl.card_pos) (by exact_mod_cast (card_image_le (s:=L) (f:=dropAt i)))
  rw [LinearMap.comp_apply,← hw,Nat.cast_add,Nat.cast_one]
  ring_nf
  linarith [Real.sqrt_nonneg (0.4:ℝ)]

lemma p_cost (g : Geometry m r) {v : Tri m r} (hv : Span v R) (hr : 0 < (R:ℝ))
    (hn : v ≠ 0) : lg (g.P v) ≤ lg R + ((m:ℝ)+0.575*r)/1.575 := by
  have h : g.P v ≤ (R:ℝ)* (2:ℝ)^(((m:ℝ)+0.575*r)/1.575) := by
    obtain ⟨u,hu,he⟩ := hv
    rw [← he]
    apply (g.psub _).trans
    simpa using sum_le_sum (s:=univ) (fun i _ => g.ray _ (hu i))
  have he := lg_mono (g.ppos _ hn) h
  rwa [lg_mul hr (by positivity),lg_rpow] at he

lemma lump (g : Geometry m r) (G : Code r m) (d : Bits r) (B : Bits r → Bits m → ℂ)
    (hs : Supported G d (twoBalls (G d)) B) :
    g.Q (atBlock d B) ≤ (2:ℝ)^((base m r + 22)/2.8)*0.914^wt (G d) := by
  have hh : (twoBalls (G d)).Nonempty := by
    refine ⟨0,mem_union_left _ ?_⟩
    simp [smallBall,wt,s]; positivity
  have hl := lg_mono (by exact_mod_cast hh.card_pos : (0:ℝ)<(twoBalls (G d)).card) (labels_count (G d))
  rw [lg_mul (by norm_num) (by positivity),lg_rpow,show lg 2 = 1 by exact div_self log2pos.ne'] at hl
  apply (g.block G d _ _ hh hs).trans
  rw [← le_lg_iff (by positivity),lg_mul (by positivity) (by positivity),lg_rpow,lg_natpow]
  have hd : Real.sqrt 0.4 ≤ 0.632456 := by rw [Real.sqrt_le_iff];norm_num
  have hn := Nat.cast_nonneg (α:=ℝ) (wt (G d))
  have hx := mul_le_mul_of_nonneg_right hd hn
  have hy := mul_le_mul_of_nonneg_left logCorr.1 hn
  ring_nf at hl hx hy ⊢
  linarith only [hl,hx,hy,hn]

lemma q_cost (g : Geometry m r) (G : Code r m) (hg : Good G) {Y : Rect m r} (hy : Y ≠ 0)
    (h0 : ∀ a x, Y 0 a x = 0)
    (hs : ∀ d, d ≠ 0 → Supported G d (twoBalls (G d)) (Y d)) :
    lg (g.Q Y) ≤ (base m r+22)/2.8 - 0.02964*m := by
  have he : (∑ d ∈ univ.erase (0:Bits r), atBlock d (Y d)) = Y := by
    funext k a x
    simp only [sum_apply,atBlock,sum_ite_eq,mem_erase,mem_univ,and_true]
    by_cases hk : k = 0 <;> simp [hk,h0]
  have hh := g.qsub (univ.erase (0:Bits r)) (fun d => atBlock d (Y d))
  rw [he] at hh
  have hu := hh.trans (sum_le_sum (fun d hd => lump g G d (Y d) (hs d (mem_erase.mp hd).1)))
  rw [← mul_sum] at hu
  have ht := lg_mono (g.qpos _ hy) (hu.trans (mul_le_mul_of_nonneg_left hg.2.1 (by positivity)))
  rw [lg_mul (by positivity) (by positivity),lg_rpow,lg_rpow] at ht
  linarith

lemma geometry_gap (g : Geometry m r) (G : Code r m) (hg : Good G)
    (hm : (10:ℝ)^16 ≤ m) (hr : (r:ℝ) = 0.03375*m)
    {X Z : Tri m r} (hx : Span X R) (hz : Span Z R) (hp : 0 < (R:ℝ))
    (Y : Rect m r) (h0 : ∀ a x, Y 0 a x = 0)
    (hs : ∀ d, d ≠ 0 → Supported G d (twoBalls (G d)) (Y d))
    (he : rel (join X Z - Y - Iden m r) ≤ 0.03) :
    0.00527*((m:ℝ)*5/3) ≤ lg R := by
  have hc := g.compare _ he
  have hi : 1000 ≤ base m r := by unfold base;linarith
  by_contra! h
  have h1 : g.H (join X Z) ≤ base m r - 10 := by
    by_cases h0 : join X Z = 0
    · rw [h0,g.zero];linarith
    have x0 : X ≠ 0 := by intro e;apply h0;funext d a x;simp [join,e]
    have z0 : Z ≠ 0 := by intro e;apply h0;funext d a x;simp [join,e]
    have hl := g.glue _ _ h0
    have hw := mul_le_mul_of_nonneg_left wireV (show 0 ≤ base m r by linarith)
    have hx' := p_cost g hx hp x0
    have hz' := p_cost g hz hp z0
    unfold scale at hw hl; unfold base at hw hl ⊢
    ring_nf at hw hl hx' hz' h hr ⊢
    linarith only [hw,hl,hx',hz',h,hm,hr]
  have h2 : g.H Y ≤ base m r - 10 := by
    by_cases hy : Y = 0
    · rw [hy,g.zero];linarith
    have hw := mul_le_mul_of_nonneg_left wireU (show 0 ≤ base m r by linarith)
    have hl := g.move _ hy
    have hy' := q_cost g G hg hy h0 hs
    unfold scale at hw hl; unfold base at hw hl hy' ⊢
    ring_nf at hw hl hy' hr ⊢
    linarith only [hw,hl,hy',hr,hm]
  by_cases h0 : join X Z - Y = 0
  · rw [h0,g.zero] at hc; linarith
  linarith [g.fold _ _ h0,max_le h1 h2]
end Projector.Fold
end

/-! ## Amplify -/
noncomputable section
namespace Projector.Grouped
open Finset
open scoped ComplexConjugate
open Filter
open Projector.Current (greedy_step add_span)
variable {k R : ℕ}
lemma sum_twirl (v : Bits k → ℂ) (hv : Span v R) (h : overlap v = 1) (L : ℕ) :
    ∃ w, Span w (L*R) ∧ sqNorm (w - (L:ℂ) • T k) ≤ L*sqNorm (v-T k) := by
  have hz : overlap (v-T k) = 0 := by
    unfold overlap
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, Complex.mul_conj, ← Complex.ofReal_sum]
    change overlap v - (sqNorm (T k) : ℂ) = 0
    rw [h,norm_T]; simp
  induction L with
  | zero =>
    refine ⟨0,⟨fun _ => 0,?_,by simp⟩,by simp [sqNorm]⟩
    simp
  | succ L ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨u,hu⟩ := greedy_step (w - (L:ℂ) • T k) (twirlInput (v-T k))
      (mean_zero _ hz)
    rw [twirl_norm] at hu
    rw [Nat.succ_mul]
    refine ⟨_,add_span hw (twirl_span hv u),?_⟩
    have hsub : twirlInput (v-T k) u = twirlInput v u - T k := by
      funext a
      change (phaseT a * conj (phaseT (a+u))) * (v (a+u) - T k (a+u)) = twirlInput v u a - T k a
      rw [mul_sub]
      exact congrArg (twirlInput v u a - ·) (twirl_T u a)
    rw [hsub] at hu
    push_cast
    rw [add_smul, one_smul, show w + twirlInput v u - ((L:ℂ) • T k + T k) =
        w - (L:ℂ) • T k + (twirlInput v u - T k) by abel]
    linarith
lemma normalized {v : Bits k → ℂ} {f : ℝ} (hf : 0 < f)
    (hv : v ≠ 0) (hs : Span v R) (he : f ≤ fidelity (T k) v) :
    ∃ w, Span w R ∧ overlap w = 1 ∧ sqNorm (w-T k) ≤ 1/f := by
  have hp : 0 < sqNorm v := lt_of_not_ge (fun h => hv (eq_zero_of_norm h))
  have hz : conj (overlap v) = ∑ x, T k x * conj (v x) := by
    simp only [overlap,map_sum,map_mul,starRingEnd_self_apply]
    apply sum_congr rfl
    intros
    ring
  unfold fidelity at he
  rw [← hz,Complex.normSq_conj,le_div_iff₀ hp] at he
  have hh := (mul_pos hf hp).trans_le he
  have hn : overlap v ≠ 0 := by intro h; simp [h] at hh
  let w := fun x => (overlap v)⁻¹ * v x
  have h1 : overlap w = 1 := by
    simp only [overlap,w,mul_assoc,← mul_sum]
    exact inv_mul_cancel₀ hn
  refine ⟨w,hs.scale _,h1,?_⟩
  have h2 : sqNorm w ≤ 1/f := by
    rw [show w = (fun x => (overlap v)⁻¹ * v x) from rfl, norm_scale, map_inv₀,
        inv_mul_eq_div,div_le_div_iff₀ hh hf]
    linarith
  have h3 : sqNorm (w-T k) = sqNorm w + sqNorm (T k) - 2*(overlap w).re := by
    simp only [sqNorm, Pi.sub_apply, Complex.normSq_sub, sum_sub_distrib,
      sum_add_distrib, ← mul_sum, Complex.re_sum,overlap]
  rw [h3,norm_T,h1,Complex.one_re]
  linarith

theorem half_cost {δ f : ℝ} (hf : 0 < f) (hδ : 1-δ^2 = f)
    (hb : Budget (T k) δ R) :
    (chi (T k) (1/20) : ℝ) * f ≤ 401*R := by
  obtain ⟨u,hu,he⟩ := hb
  obtain ⟨hv,hh⟩ := fidelity_lower _ _ (norm_T k) (by linarith) he
  rw [hδ] at hh
  obtain ⟨w,hw,ho,hw'⟩ := normalized hf hv (show Span _ R from ⟨u,hu,rfl⟩) hh
  let L := ⌈400/f⌉₊
  have hl : 400/f ≤ L := Nat.le_ceil _
  have hp : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) hl
  obtain ⟨v,hv',he'⟩ := sum_twirl w hw ho L
  have hb' : Budget (T k) (1/20) (L*R) := by
    apply (hv'.scale (L:ℂ)⁻¹).budget
    have hz : (L:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [show (fun x => (L:ℂ)⁻¹ * v x) - T k =
        (fun x => (L:ℂ)⁻¹ * (v - (L:ℂ) • T k) x) by
          funext x
          simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,← mul_assoc,inv_mul_cancel₀ hz,one_mul],
        norm_scale,map_inv₀,← Complex.ofReal_natCast,Complex.normSq_ofReal,inv_mul_eq_div,
        div_le_iff₀ (mul_pos hp hp)]
    exact he'.trans ((mul_le_mul_of_nonneg_left hw' hp.le).trans (by
      linarith [mul_le_mul_of_nonneg_left (show 400*(1/f) ≤ (L:ℝ) by linarith [show 400/f = 400*(1/f) by ring]) hp.le]))
  have hL : (L:ℝ) ≤ 401/f := by
    apply (Nat.ceil_lt_add_one (a := 400/f) (by positivity)).le.trans
    field_simp
    nlinarith [sq_nonneg δ]
  have hR : (chi (T k) (1/20) : ℝ) ≤ L*(R:ℝ) := by exact_mod_cast chi_le hb'
  apply (mul_le_mul_of_nonneg_right hR hf.le).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hf).mp hL) (by positivity)

lemma make_near {v : Bits k → ℂ} {f : ℝ} (hf : 0 < f)
    (hmin : 399/400 ≤ f) (hv : v ≠ 0) (hs : Span v R) (he : f ≤ fidelity (T k) v) :
    ∃ w : Bits k → ℂ, Span w R ∧ Fold.near w := by
  have hp : 0 < sqNorm v := lt_of_not_ge (fun h => hv (eq_zero_of_norm h))
  have hz : conj (overlap v) = ∑ x, T k x * conj (v x) := by
    simp only [overlap,map_sum,map_mul,starRingEnd_self_apply]
    apply sum_congr rfl
    intros
    ring
  unfold fidelity at he
  rw [← hz,Complex.normSq_conj,le_div_iff₀ hp] at he
  have hh := (mul_pos hf hp).trans_le he
  have hn : overlap v ≠ 0 := by intro h; simp [h] at hh
  let w := fun x => (overlap v)⁻¹ * v x
  have h1 : overlap w = 1 := by
    simp only [overlap,w,mul_assoc,← mul_sum]
    exact inv_mul_cancel₀ hn
  refine ⟨w,hs.scale _,?_,?_⟩
  · rw [← h1]
    unfold coeffs walsh inBasis overlap
    simp only [dot, Pi.zero_apply,zero_mul,sum_const_zero,show sign 0=1 by simp [sign],
      one_mul,target,map_mul,← Complex.star_def,show star (normBell k) = normBell k by simp [normBell],mul_sum]
    apply sum_congr rfl;intros;ring
  have h2 : sqNorm w ≤ 1/f := by
    rw [show w = (fun x => (overlap v)⁻¹ * v x) from rfl, norm_scale, map_inv₀,
        inv_mul_eq_div,div_le_div_iff₀ hh hf]
    linarith
  exact h2.trans ((div_le_iff₀ hf).mpr (by linarith))

def HalfRate : Prop :=
  ∀ᶠ k : ℕ in atTop, 21.08*(k:ℝ) ≤ lg (chi (T (4000*k)) (1/20))

lemma half_pos (k : ℕ) : 0 < (chi (T k) (1/20) : ℝ) := by
  by_contra! h
  have hh : chi (T k) (1/20) = 0 := by exact_mod_cast le_antisymm h (by positivity)
  have he := attain (T k) (1/20)
  rw [hh] at he
  obtain ⟨u,_,hu⟩ := he
  have := (fidelity_lower _ _ (norm_T k) (by norm_num) hu).1
  simp at this

/-- Take multiples of d so that all resource counts are integral. -/
lemma remove_overhead (rate : HalfRate) {m d R : ℕ} (hm : 0 < m) (hd : 0 < d)
    {f c : ℝ} (hf : 0 < f) (hc : c*d ≤ 21.08)
    (h : ∀ n : ℕ, (chi (T (4000*(m*n))) (1/20) : ℝ)*f^(d*n) ≤ 401*(R:ℝ)^(d*n)) :
    (2:ℝ)^(c*m)*f ≤ R := by
  have hr : 0 < (R:ℝ) := by
    by_contra! hh
    have hz := le_antisymm hh (Nat.cast_nonneg (α := ℝ) R)
    have h1 := h 1
    rw [hz,mul_one d,zero_pow hd.ne',mul_zero] at h1
    exact (not_lt.mpr h1) (mul_pos (half_pos _) (by positivity))
  rw [← le_div_iff₀ hf, ← le_lg_iff (div_pos hr hf)]
  have he : lg (R/f) = lg R - lg f := by unfold lg; rw [Real.log_div hr.ne' hf.ne', sub_div]
  rw [he]
  by_contra! hh
  let gap := c*m - (lg R - lg f)
  have hg : 0 < gap := by unfold gap; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 rate
  obtain ⟨l,hl⟩ := exists_nat_gt (lg 401 / gap)
  let n := N+l
  have hn : l ≤ d*n := by
    exact le_trans (show l ≤ n by unfold n; omega) (Nat.le_mul_of_pos_left n hd)
  have hk : N ≤ m*n := le_trans (show N ≤ n by unfold n; omega) (Nat.le_mul_of_pos_left n hm)
  have hbig := (div_lt_iff₀ hg).mp (hl.trans_le (Nat.cast_le.mpr hn))
  have hs := lg_mono (mul_pos (half_pos _) (pow_pos hf (d*n))) (h n)
  rw [lg_mul (half_pos _) (by positivity),lg_mul (by norm_num) (by positivity),
    lg_natpow,lg_natpow] at hs
  have ht := hN _ hk
  dsimp only [gap] at hbig
  push_cast at hbig hs ht
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (m:ℝ)*n by positivity)]

variable {V : ℕ → Type} [∀ m, AddCommGroup (V m)] [∀ m, Module Bit (V m)]
  [∀ m, Fintype (V m)]

theorem linear_fidelity (rate : HalfRate) (t : ∀ m, V m → ℂ) (pow : Powers t)
    (d : ℕ) (hd : 0 < d) (c : ℝ) (hc : c*d ≤ 21.08)
    (convert : ∀ k δ R, Budget (t (d*k)) δ R → Budget (T (4000*k)) δ R)
    {m : ℕ} (hm : 0 < m) (v : V m → ℂ) (hv : v ≠ 0) :
    (2:ℝ)^(c*m)*fidelity (t m) v ≤ chi v 0 := by
  by_cases hf : 0 < fidelity (t m) v
  · apply remove_overhead rate hm hd hf hc
    intro n
    obtain ⟨δ,_,he,hb⟩ := pow m (d*n) (d*(m*n)) _ v hv (attain v 0) (by nlinarith)
    have hh := half_cost (pow_pos hf (d*n)) he (convert _ _ _ hb)
    push_cast at hh
    exact hh
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hf)).trans (by positivity)


theorem from_rate (h : HalfRate) (m : ℕ) (hm : 0 < m) (δ : ℝ) (hd : δ^2 < 1) :
    (2:ℝ)^((0.00527:ℝ)*m)*(1-δ^2) ≤ chi (T m) δ :=
  Current.approx (norm_T m)
    (linear_fidelity h T powers_T 4000 (by decide) 0.00527 (by norm_num) (fun _ _ _ => id) hm) δ hd

end Projector.Grouped
end

/-! ## Final -/
noncomputable section
namespace Projector.Fold
open Finset Filter
set_option maxHeartbeats 2000000
variable {r m b : ℕ}
lemma small_tail (hm : (10:ℝ)^16 ≤ m) (hb : 3*b=m) :
    2*((N m b:ℝ)+1)^2 * (2:ℝ)^(-0.00005*(m:ℝ)) + 0.0201 ≤ 0.03 := by
  have hn : (N m b:ℝ) ≤ 2*m := by exact_mod_cast (show N m b ≤ 2*m by unfold N; omega)
  have hl := (lg_mono (by positivity : 0 < (N m b:ℝ)+1)
    (show (N m b:ℝ)+1 ≤ 2*(m:ℝ)+1 by linarith)).trans (Projector.log_labels (by linarith))
  have hx : 2*((N m b:ℝ)+1)^2 * (2:ℝ)^(-0.00005*(m:ℝ)) ≤ (2:ℝ)^(-(10:ℝ)) := by
    rw [← lg_le_iff (by positivity),lg_mul (by positivity) (by positivity),
      lg_mul (by norm_num) (by positivity),lg_rpow,lg_natpow,
      show lg 2 = 1 by exact div_self log2pos.ne']
    push_cast at hl ⊢
    linarith
  rw [show (2:ℝ)^(-(10:ℝ)) = 1/1024 by norm_num [Real.rpow_neg,Real.rpow_ofNat]] at hx
  linarith

theorem reconstruction (G : Code r m) (hg : Good G) {v : Err m b → ℂ} (hv : near v)
    (hm : (10:ℝ)^16 ≤ m) (hb : 3*b=m) :
    ∃ (τ σ : Mix m b) (u t : Err m b), rel (err G v τ σ u t) ≤ 0.03 := by
  have hw (d : Bits r) (hd : d ≠ 0) : 0 < wt (G d) := by
    have : 0 < (wt (G d):ℝ) := by linarith [hg.1 d hd]
    exact_mod_cast this
  have he := residual_mean G hv hb hw
  have hb' := mul_le_mul_of_nonneg_left hg.2.2 (by positivity : 0 ≤ 2*((N m b:ℝ)+1)^2)
  obtain ⟨τ,h1⟩ := av_choose (fun τ => av (fun σ => av (fun u => av (fun t => rel (err G v τ σ u t)))))
  obtain ⟨σ,h2⟩ := av_choose (fun σ => av (fun u => av (fun t => rel (err G v τ σ u t))))
  obtain ⟨u,h3⟩ := av_choose (fun u => av (fun t => rel (err G v τ σ u t)))
  obtain ⟨t,h4⟩ := av_choose (fun t => rel (err G v τ σ u t))
  refine ⟨τ,σ,u,t,h4.trans (h3.trans (h2.trans (h1.trans (he.trans ?_))))⟩
  exact (add_le_add hb' le_rfl).trans (small_tail hm hb)

theorem half (geom : ∀ k : ℕ, 0 < k → Geometry (2400*k) (81*k)) : Grouped.HalfRate := by
  filter_upwards [eventually_ge_atTop (10^16:ℕ)] with k hk
  have hm : (10:ℝ)^16 ≤ (↑(2400*k:ℕ):ℝ) := by exact_mod_cast (show 10^16 ≤ 2400*k by omega)
  have hr : ((81*k:ℕ):ℝ) = 0.03375*↑(2400*k:ℕ) := by push_cast;ring
  have hn : 4000*k=N (2400*k) (800*k) := by unfold N;omega
  rw [hn]
  obtain ⟨G,hg⟩ := choose_code (by linarith : (10:ℝ)^12 ≤ (↑(2400*k:ℕ):ℝ)) hr
  obtain ⟨V,hV,he⟩ := attain (T (N (2400*k) (800*k))) (1/20)
  obtain ⟨hv,hf⟩ := fidelity_lower _ _ (norm_T _) (by norm_num) he
  obtain ⟨v,hs,ha⟩ := Grouped.make_near (f:=1-(1/20)^2) (by norm_num) (by norm_num) hv
    (show Span _ (chi (T (N (2400*k) (800*k))) (1/20)) from ⟨V,hV,rfl⟩) hf
  obtain ⟨τ,σ,u,t,he'⟩ := reconstruction (b:=800*k) G hg ha hm (by omega)
  have hh := geometry_gap (geom k (by omega)) G hg hm hr (src_span G hs τ u) (src_span G hs σ t)
    (Grouped.half_pos _) (corr G v τ σ u t) (corr_zero G ha τ σ u t)
    (corr_block G v τ σ u t) (by unfold corr;convert he' using 2;abel)
  unfold N at hh ⊢
  push_cast at hh
  linarith

theorem complement_bound (geom : ∀ k : ℕ, 0 < k → Geometry (2400*k) (81*k))
    (n:ℕ) (hn : 1 ≤ n) (δ:ℝ) (h0:0≤δ) (h1:δ<1) :
    (1-δ^2)*(2:ℝ)^((527/100000:ℝ)*n) ≤ (chi (T n) δ:ℝ) := by
  rw [mul_comm, show (527/100000 : ℝ) = 0.00527 by norm_num]
  exact Grouped.from_rate (half geom) n hn δ (by nlinarith)

theorem comparison : 0.0052 * (1+1.34/100) < (527/100000 : ℝ) ∧
    (527/100000 : ℝ) < 0.0052*(1+1.35/100) := by constructor <;> norm_num

/-- Source threshold for the fixed parameters of the December 16 encoding.
This compares one numerical choice, not the optimum over all encodings. -/
def previousSource : ℝ :=
   ((1-0.575)*(1/30)-(1+1/30)*(1-0.6*0.575-0.8*height 0.575)) / ((1+0.575)*(5/3))

theorem source_comparison :
    0.0052089 < previousSource ∧ previousSource < 0.005209 ∧ 0.005209 < (527/100000:ℝ) := by
  have hv : 0.8181534 ≤ height 0.575 := by
    unfold height; apply Real.le_sqrt_of_sq_le; norm_num
  have hw : height 0.575 ≤ 0.81815341 := by
    unfold height; rw [Real.sqrt_le_iff]; norm_num
  unfold previousSource
  constructor
  · ring_nf;linarith
  constructor
  · ring_nf;linarith
  norm_num
end Projector.Fold

#print Projector.Fold.Geometry
#print Projector.chi
#print Projector.Budget
#print Projector.Ray
#print Projector.T
#check Projector.Fold.complement_bound
#print axioms Projector.Fold.choose_code
#print axioms Projector.Fold.corr_block
#print axioms Projector.Fold.reconstruction
#print axioms Projector.Fold.complement_bound
#print axioms Projector.Fold.comparison
#print axioms Projector.Fold.even_support
#print axioms Projector.Fold.source_comparison
end
