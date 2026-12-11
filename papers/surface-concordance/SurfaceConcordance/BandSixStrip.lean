import SurfaceConcordance.GraphSixCores
import SurfaceConcordance.BandSixSpatial

/-! Pass from the actual Klein bottle quotient and its attached annuli
to the strip with the deck transformation used in the band move. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Band Topology Set CategoryTheory Separation
open Klein (Ann Mobius rim reflect)
open scoped Classical ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Type} [TopologicalSpace S] {f : C(S,N)} {c : C(Cycle,S)}

def toAnn (x : Cylinder) : Ann :=
  (projIcc 0 1 zero_le_one ((1-x.2)/2),x.1)
def parametrization (b : C(Mobius,N)) : Cylinder → N := b ∘ reflect.q ∘ toAnn

theorem toAnn_cont : Continuous toAnn := continuous_projIcc.comp (by fun_prop) |>.prodMk continuous_fst
theorem toAnn_val {x : Cylinder} (hx : x ∈ strip) : ((toAnn x).1:ℝ) = (1-x.2)/2 := by
  have k : (1-x.2)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2.2],by linarith [hx.2.1]⟩
  simp only [toAnn,projIcc_of_mem _ k]

theorem toAnn_fiber (x : Cylinder) (hx : x ∈ strip) (y : Cylinder) (hy : y ∈ strip) :
    reflect.q (toAnn x) = reflect.q (toAnn y) ↔ y = x ∨ y = twist x := by
  rw [reflect.eq]
  constructor
  · rintro (h|h)
    · have e := congrArg (fun a : Ann => (a.1:ℝ)) h
      change ((toAnn y).1:ℝ) = (toAnn x).1 at e
      rw [toAnn_val hx,toAnn_val hy] at e
      exact .inl (Prod.ext (congrArg Prod.snd h) (by linarith))
    · have e : ((toAnn y).1:ℝ) = 1 - (toAnn x).1 := congrArg (fun a : Ann => (a.1:ℝ)) h
      rw [toAnn_val hx,toAnn_val hy] at e
      exact .inr (Prod.ext (congrArg Prod.snd h) (show y.2 = -x.2 by linarith))
  · rintro (rfl|rfl)
    · exact .inl rfl
    refine .inr (Prod.ext (Subtype.ext ?_) rfl)
    change ((toAnn (twist x)).1:ℝ) = 1 - (toAnn x).1
    rw [toAnn_val hx,toAnn_val hy]
    simp only [twist]
    ring

theorem toAnn_rim (x : Cylinder) (hx : x ∈ strip) :
    reflect.q (toAnn x) ∈ range Klein.rim ↔ x.2 = -1 ∨ x.2 = 1 := by
  have edge (u : Cycle) : toAnn (u,1) = (0,u) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [toAnn_val (x:=(u,1)) ⟨mem_univ _,by norm_num,le_rfl⟩]
    norm_num
  constructor
  · rintro ⟨u,h⟩
    change reflect.q (0,u) = _ at h
    rw [← edge] at h
    rcases (toAnn_fiber _ ⟨mem_univ _,by norm_num,le_rfl⟩ x hx).mp h with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  · rintro (h|h)
    · refine ⟨x.1+half,?_⟩
      change reflect.q (0,_) = _
      rw [← edge]
      apply (toAnn_fiber _ ⟨mem_univ _,by norm_num,le_rfl⟩ x hx).mpr
      exact .inr (Prod.ext (by simp [twist,add_assoc,half_add_half]) h)
    · refine ⟨x.1,?_⟩
      change reflect.q (0,_) = _
      rw [← edge]
      exact congrArg (reflect.q ∘ toAnn) (Prod.ext rfl h.symm)

theorem strip_data (b : C(Mobius,N)) (hb : IsClosedEmbedding b)
    (rim_eq : ∀ u, b (Klein.rim u) = f (c u)) (cut : b ⁻¹' range f = range Klein.rim) :
    ContinuousOn (parametrization b) strip ∧
    (∀ x ∈ strip, ∀ y ∈ strip, parametrization b x = parametrization b y ↔ y = x ∨ y = twist x) ∧
    (∀ x ∈ strip, parametrization b x ∈ range f ↔ x.2 = -1 ∨ x.2 = 1) ∧
    parametrization b '' strip ∩ range f = range (f.comp c) := by
  have hit (x) (hx : x ∈ strip) : parametrization b x ∈ range f ↔ x.2 = -1 ∨ x.2 = 1 := by
    change reflect.q (toAnn x) ∈ b ⁻¹' range f ↔ _
    rw [cut,toAnn_rim x hx]
  refine ⟨(b.continuous.comp (reflect.continuous_q.comp toAnn_cont)).continuousOn,
    fun x hx y hy => hb.injective.eq_iff.trans (toAnn_fiber x hx y hy),hit,?_⟩
  ext p
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    obtain ⟨u,hu⟩ := (toAnn_rim x hx).mpr ((hit _ hx).mp h)
    exact ⟨u,(rim_eq _).symm.trans (congrArg b hu)⟩
  · rintro ⟨u,rfl⟩
    have h : (u,(1:ℝ)) ∈ strip := ⟨mem_univ _,by norm_num,le_rfl⟩
    have e : toAnn (u,1) = (0,u) := Prod.ext (Subtype.ext (by rw [toAnn_val h]; norm_num)) rfl
    exact ⟨⟨(u,1),h,(congrArg (b ∘ reflect.q) e).trans (rim_eq u)⟩,mem_range_self _⟩

theorem strip_paths (H : oldCircle.Homotopy (f.comp c)) (n : ℤ)
    (b : C(Mobius,N)) (old : ∀ x, b (shrink x) = includedBand n x)
    (added : ∀ z, b (outer z) = H z) :
    (∀ u : I, radialNew H n u = parametrization b (0,1-u.val)) ∧
    (∀ u : I, centralTurn n u = parametrization b (ang (u.val/2),0)) ∧
    centre n = parametrization b (0,0) := by
  obtain ⟨r,g,_⟩ := extended_core H n b old added
  have rad (u : I) : radialNew H n u = parametrization b (0,1-u.val) := by
    have k : ((0,1-u.val) : Cylinder) ∈ strip :=
      ⟨mem_univ _,by dsimp; linarith [u.property.2],by dsimp; linarith [u.property.1]⟩
    refine (r u).trans (congrArg (b ∘ reflect.q) (Prod.ext (Subtype.ext ?_) rfl))
    rw [toAnn_val k]
    change u.val/2 = (1-(1-u.val))/2
    ring
  refine ⟨rad,?_,by simpa using (radialNew H n).target.symm.trans (rad 1)⟩
  intro u
  refine (g u).trans (congrArg (b ∘ reflect.q) (Prod.ext (Subtype.ext ?_) rfl))
  rw [toAnn_val (x:=(ang (u.val/2),0)) ⟨mem_univ _,by norm_num,by norm_num⟩]
  change (1:ℝ)/2 = (1-0)/2
  ring

end SurfaceConcordance.GraphBuild.Cyclic

