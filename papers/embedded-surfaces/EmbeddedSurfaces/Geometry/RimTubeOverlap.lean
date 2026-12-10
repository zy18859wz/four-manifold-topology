import EmbeddedSurfaces.Geometry.SeedKnotBasepoint

/-! The punctured overlap of a framed long-knot neighborhood with its
complement, using the angular coordinate of the given tubular frame. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.TubeOverlap
open RimIncidence
variable {k : LongArc} {s : Cutoff k} (T : FramedTube s)
abbrev U (k : LongArc) : Set Slice := (range k.arc)ᶜ
abbrev V := T.tube.target
abbrev W := U k ∩ V T
abbrev Rad := Ioo (0:ℝ) 2
private instance : ContractibleSpace Rad := (convex_Ioo ..).contractibleSpace ⟨1,by constructor <;> norm_num⟩
private theorem inTube {u : ℝ} {z : ℂ} (hz : ‖z‖ < 2) : (u,z) ∈ T.tube.source := by
  rw [T.domain]; exact ⟨mem_univ _,by simpa [Metric.mem_ball] using hz⟩
theorem cover : U k ∪ V T = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x ∈ range k.arc
  · obtain ⟨u,rfl⟩ := h
    exact Or.inr (T.center u ▸ T.tube.map_source (inTube T (u:=u) (z:=0) (by norm_num)))
  · exact Or.inl h

theorem contractible : ContractibleSpace (V T) := by
  have source : ContractibleSpace T.tube.source := by
    rw [T.domain]
    exact ((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_ball (0:ℂ) 2)).contractibleSpace
      ⟨(0,0),mem_univ _,by simp⟩
  exact T.tube.toOpenPartialHomeomorph.toHomeomorphSourceTarget.symm.contractibleSpace_iff.mpr source

private abbrev uv (x : W T) := T.tube.symm x.val
private theorem bounded (x : W T) : ‖(uv T x).2‖<2 := by
  have h := T.tube.map_target x.2.2
  rw [T.domain] at h
  simpa [Metric.mem_ball,uv] using h.2
private theorem nz (x : W T) : (uv T x).2 ≠ 0 := by
  intro h
  apply x.2.1
  refine ⟨(uv T x).1,?_⟩
  rw [←T.center]
  rw [←h]
  exact T.tube.right_inv x.2.2
private theorem continuous_uv : Continuous (uv T) :=
  T.tube.toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous continuous_subtype_val (fun x => x.2.2)
private def angle (x : W T) : Circle :=
  ⟨‖(uv T x).2‖⁻¹ • (uv T x).2,by apply mem_sphere_zero_iff_norm.mpr; simp [norm_ne_zero_iff.mpr (nz T x)]⟩
private theorem cont_angle : Continuous (angle T) := by
  apply Continuous.subtype_mk
  exact (((continuous_uv T).snd.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz T x))).smul (continuous_uv T).snd)
private def polarPoint (p : Circle × (ℝ × Rad)) : Slice := (p.2.1,p.2.2.val • (p.1:ℂ))
private theorem polar_bound (p : Circle × (ℝ × Rad)) : ‖(polarPoint p).2‖<2 := by
  simpa [polarPoint,norm_smul,Real.norm_eq_abs,abs_of_pos p.2.2.property.1] using p.2.2.property.2
private theorem polar_ne (p : Circle × (ℝ × Rad)) : (polarPoint p).2 ≠ 0 :=
  smul_ne_zero p.2.2.property.1.ne' p.1.coe_ne_zero

def polar : (Circle × (ℝ × Rad)) ≃ₜ W T where
  toFun p := ⟨T.tube (polarPoint p),T.avoids_arc _ (polar_ne p) (polar_bound p),T.tube.map_source (inTube T (polar_bound p))⟩
  invFun x := (angle T x,(uv T x).1,⟨‖(uv T x).2‖,norm_pos_iff.mpr (nz T x),bounded T x⟩)
  left_inv p := by
    have eqn : T.tube.symm (T.tube (polarPoint p))=polarPoint p := T.tube.left_inv (inTube T (polar_bound p))
    apply Prod.ext
    · apply Subtype.ext
      change ‖(T.tube.symm (T.tube (polarPoint p))).2‖⁻¹ • (T.tube.symm (T.tube (polarPoint p))).2 = _
      rw [eqn]
      simp [polarPoint,Real.norm_eq_abs,abs_of_pos p.2.2.property.1,p.2.2.property.1.ne']
    · apply Prod.ext
      · change (T.tube.symm (T.tube (polarPoint p))).1 = p.2.1
        rw [eqn]
        rfl
      · apply Subtype.ext
        change ‖(T.tube.symm (T.tube (polarPoint p))).2‖=_
        rw [eqn]
        simp [polarPoint,abs_of_pos p.2.2.property.1]
  right_inv x := by
    apply Subtype.ext
    trans T.tube (uv T x)
    swap
    · exact T.tube.right_inv x.2.2
    apply congrArg T.tube
    apply Prod.ext
    · rfl
    · change ‖(uv T x).2‖ • (‖(uv T x).2‖⁻¹ • (uv T x).2)=(uv T x).2
      simp [norm_ne_zero_iff.mpr (nz T x)]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply T.tube.toOpenPartialHomeomorph.continuousOn_toFun.comp_continuous _ (fun p => inTube T (polar_bound p))
    unfold polarPoint
    fun_prop
  continuous_invFun := (cont_angle T).prodMk ((continuous_uv T).fst.prodMk ((continuous_uv T).snd.norm.subtype_mk _))

theorem connected : PathConnectedSpace (W T) := (polar T).pathConnectedSpace

private def coordinates (z : Circle) : Circle × (ℝ × Rad) := (z,s.d,⟨1,by constructor <;> norm_num⟩)
private def sectionCoord : C(Circle,Circle × (ℝ × Rad)) := ⟨coordinates (s:=s), by unfold coordinates; fun_prop⟩
def circle : C(Circle,W T) := (polar T).toHomotopyEquiv.toFun.comp (sectionCoord (s:=s))
theorem on_circle :
    (ContinuousMap.inclusion (inter_subset_left : W T ⊆ U k)).comp (circle T) = FramedTube.endCircle s := by
  ext z : 1
  apply Subtype.ext
  change T.tube (s.d,(1:ℝ) • (z:ℂ)) = (s.d,s.d • (z:ℂ))
  rw [one_smul,T.ends _ (by rw [abs_of_pos s.hd]) _ (by simp)]
theorem circle_bijective : Bijective (onLoops (circle T) 1) := by
  let y : ℝ × Rad := (s.d,⟨1,by constructor <;> norm_num⟩)
  let : Unique (Loops _ y) := uniqueOfSubsingleton 1
  let E := (product (1:Circle) y).trans (MulEquiv.prodUnique (N:=Loops _ y))
  have idEq (x : Loops Circle 1) : E (onLoops (sectionCoord (s:=s)) 1 x)=x := by
    change onLoops (ContinuousMap.fst : C(Circle × (ℝ × Rad),Circle)) _ (onLoops (sectionCoord (s:=s)) 1 x)=x
    rw [←onLoops_comp]
    apply toPathClass_injective
    change (toPathClass x).map (ContinuousMap.id Circle)=toPathClass x
    induction toPathClass x using Path.Homotopic.Quotient.ind with | mk p => rfl
  have b : Bijective (onLoops (sectionCoord (s:=s)) 1) := by
    refine ⟨fun {a b} h => (idEq a).symm.trans ((congrArg E h).trans (idEq b)),fun z => ⟨E z,E.injective (idEq _)⟩⟩
  change Bijective (onLoops ((polar T).toHomotopyEquiv.toFun.comp (sectionCoord (s:=s))) 1)
  have eqn : ⇑(onLoops ((polar T).toHomotopyEquiv.toFun.comp (sectionCoord (s:=s))) 1) =
      (loopEquiv (polar T).toHomotopyEquiv ((sectionCoord (s:=s)) 1)) ∘ (onLoops (sectionCoord (s:=s)) 1) :=
    funext (fun x => onLoops_comp _ _ _ x)
  rw [eqn]
  exact (loopEquiv (polar T).toHomotopyEquiv _).bijective.comp b

end EmbeddedSurfaces.Geometry.Rim.TubeOverlap
#print axioms EmbeddedSurfaces.Geometry.Rim.TubeOverlap.polar
#print axioms EmbeddedSurfaces.Geometry.Rim.TubeOverlap.on_circle
#print axioms EmbeddedSurfaces.Geometry.Rim.TubeOverlap.circle_bijective
