import SurfaceConcordance.SevenJoin
import SurfaceConcordance.SevenSlice
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Geometric Set Topology
open Klein (Ann Mobius V reflect rim)
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Band Filter

def thin : Set ℝ := Ioo (-1/64) (1/64)
def domain3 : Set (Plane × ℝ) := slab ∩ Prod.snd ⁻¹' thin
def clipW : C(ℝ,Width) :=
  ⟨projIcc _ _ (by norm_num),continuous_projIcc⟩
theorem clipW_val {u : ℝ} (hu : u ∈ thin) : (clipW u).val = u := by
  have h : u ∈ Icc (-1/32:ℝ) (1/32) :=
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
  simp only [clipW,ContinuousMap.coe_mk,projIcc_of_mem _ h]
theorem thin_neg {u : ℝ} (hu : u ∈ thin) : -u ∈ thin :=
  ⟨by linarith [hu.2],by linarith [hu.1]⟩
theorem clipW_neg {u : ℝ} (hu : u ∈ thin) : clipW (-u) = revW (clipW u) :=
  Subtype.ext ((clipW_val (thin_neg hu)).trans (congrArg Neg.neg (clipW_val hu).symm))
theorem zero_thin : (0:ℝ) ∈ thin := by constructor <;> norm_num
def feed : C(Plane × ℝ,Flat) :=
  ⟨fun x => (toAnn (angular x.1),clipW x.2),
    (toAnn_cont.comp (angular_cont.comp continuous_fst)).prodMk
      (clipW.continuous.comp continuous_snd)⟩
def boxParam : C(Plane × ℝ,Box) := boxQ.comp feed

theorem boxParamAxis (y : Plane) : boxParam (y,0) = axisBox (sample (angular y)) := by
  have e : clipW 0 = zeroW := Subtype.ext (clipW_val zero_thin)
  exact congrArg (fun w => boxQ (toAnn (angular y),w)) e
theorem boxParamFace (z : Plane × ℝ) (hz : z ∈ domain3) :
    boxBase (boxParam z) ∈ range Klein.rim ↔ z ∈ frontier slab := by
  rw [slab_frontier z.1 z.2,strip_frontier]
  exact toAnn_rim _ hz.1.1

theorem boxParam_local (x : Plane × ℝ) :
    ∃ U ∈ 𝓝 x, InjOn boxParam (U ∩ domain3) := by
  let R : Plane × ℝ → (I × Width) × Cycle := fun z => (((feed z).1.1,(feed z).2),(feed z).1.2)
  have cont : Continuous R := by unfold R; fun_prop
  obtain ⟨O,op,mem,inj⟩ := boxFlip.cov.isLocalHomeomorph.isLocallyInjective (R x)
  obtain ⟨V,v,iv⟩ := angular_local x.1
  refine ⟨(R ⁻¹' O) ∩ Prod.fst ⁻¹' V,
    inter_mem (cont.continuousAt (op.mem_nhds mem)) (continuousAt_fst v),?_⟩
  intro y hy z hz e
  have k : R y = R z := inj hy.1.1 hz.1.1 e
  have a : ((toAnn (angular y.1)).1 : ℝ) = (toAnn (angular z.1)).1 :=
    congrArg (fun p => (p.1.1:ℝ)) k
  rw [toAnn_val hy.2.1.1,toAnn_val hz.2.1.1] at a
  refine Prod.ext (iv hy.1.2 hz.1.2 (Prod.ext (congrArg Prod.snd k) (by linarith))) ?_
  exact (clipW_val hy.2.2).symm.trans ((congrArg (fun p => (p.1.2:ℝ)) k).trans (clipW_val hz.2.2))


def step3 (a σ : ℝ) (x : Plane × ℝ) : Plane × ℝ := ((x.1.1+a,σ*x.1.2),σ*x.2)

theorem step3_maps (a σ : ℝ) (s : σ = 1 ∨ σ = -1) :
    MapsTo (step3 a σ) domain3 domain3 := by
  intro x hx
  rcases s with rfl|rfl
  · simp only [step3,one_mul]
    exact ⟨⟨⟨mem_univ _,hx.1.1.2⟩,mem_univ _⟩,hx.2⟩
  · simp only [step3,neg_one_mul]
    exact ⟨⟨⟨mem_univ _,(twist_strip _ hx.1.1).2⟩,mem_univ _⟩,thin_neg hx.2⟩

theorem boxParam_step (x y : Plane × ℝ) (hx : x ∈ domain3) (hy : y ∈ domain3)
    (e : boxParam x = boxParam y) :
    ∃ a σ : ℝ, (σ = 1 ∨ σ = -1) ∧ step3 a σ x = y ∧
      ∀ z ∈ domain3, boxParam (step3 a σ z) = boxParam z := by
  let a := y.1.1 - x.1.1
  have ea : x.1.1 + a = y.1.1 := by unfold a; ring
  have tr (z : Plane × ℝ) : ang (z.1.1+a) = ang z.1.1 + (ang y.1.1-ang x.1.1) := by
    simp [ang,a,AddCircle.coe_add,AddCircle.coe_sub]
  have r : ((feed x).1.1:ℝ) = (1-x.1.2)/2 := toAnn_val hx.1.1
  have t : ((feed y).1.1:ℝ) = (1-y.1.2)/2 := toAnn_val hy.1.1
  rcases (box_eq (feed x) (feed y)).mp e with k|k
  · have b : ang y.1.1 = ang x.1.1 := congrArg (fun p => p.1.2) k
    have c : y.1.2 = x.1.2 := by rw [k,r] at t; linarith
    have d : y.2 = x.2 := (clipW_val hy.2).symm.trans ((congrArg (fun p => p.2.val) k).trans (clipW_val hx.2))
    refine ⟨a,1,.inl rfl,Prod.ext (Prod.ext ea (by simp [step3,c])) (by simp [step3,d]),?_⟩
    intro z _
    have u := tr z
    rw [b,sub_self,add_zero] at u
    apply congrArg boxQ
    exact Prod.ext (Prod.ext (by simp [feed,toAnn,angular,step3]) u) (by simp [feed,step3])
  · have b : ang y.1.1 = ang x.1.1 + half := congrArg (fun p => p.1.2) k
    have c : y.1.2 = -x.1.2 := by
      have u : ((feed y).1.1:ℝ) = 1 - (feed x).1.1 := congrArg (fun p => p.1.1.val) k
      linarith
    have d : y.2 = -x.2 := (clipW_val hy.2).symm.trans
      ((congrArg (fun p => p.2.val) k).trans (congrArg Neg.neg (clipW_val hx.2)))
    refine ⟨a,-1,.inr rfl,Prod.ext (Prod.ext ea (by simp [step3,c])) (by simp [step3,d]),?_⟩
    intro z hz
    have u := tr z
    rw [b,add_sub_cancel_left] at u
    refine (congrArg boxQ (show feed (step3 a (-1) z) = rotateBox (feed z) from ?_)).trans (box_turn _)
    refine Prod.ext (Prod.ext (Subtype.ext ?_) u) ?_
    · change ((toAnn (angular (step3 a (-1) z).1)).1:ℝ) = 1 - (toAnn (angular z.1)).1
      rw [toAnn_val (step3_maps a _ (.inr rfl) hz).1.1,toAnn_val hz.1.1]
      simp only [step3,angular]
      ring
    · change clipW (-1*z.2) = revW (clipW z.2)
      rw [neg_one_mul,clipW_neg hz.2]

end SurfaceConcordance.GraphBuild.Cyclic
