import EmbeddedSurfaces.Topology.Puncture
import EmbeddedSurfaces.Geometry.SeedConnected
import EmbeddedSurfaces.Geometry.SeedRound

/-! Restoring the stereographic pole in the complement of the compact planar double.
The comparison is induced by the actual inclusion and preserves crossing loops. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.Complement
open Set Topology OAI.AlgebraicTopology.VanKampen RimIncidence

def function (g : ℕ) : C(Space,ℝ) := ⟨level g,(level_smooth g).continuous⟩
abbrev Affine (g : ℕ) := Equatorial.Exterior (function g)
private theorem regions (g : ℕ) (j : Bool) : IsPathConnected (Equatorial.region (function g) j) := by
  cases j
  · exact inside_pathConnected g
  · exact outside_pathConnected g
private def sample (g : ℕ) (j : Bool) : Equatorial.region (function g) j :=
  ⟨(regions g j).nonempty.choose,(regions g j).nonempty.choose_spec⟩
private def topPoint (g : ℕ) : Equatorial.upper (function g) :=
  ⟨⟨(0,1),Or.inr one_ne_zero⟩,by change -|level g 0| < 1; exact (neg_nonpos.mpr (abs_nonneg _)).trans_lt zero_lt_one⟩
private def bottomPoint (g : ℕ) : Equatorial.lower (function g) :=
  ⟨⟨(0,-1),Or.inr (neg_ne_zero.mpr one_ne_zero)⟩,by change (-1:ℝ) < |level g 0|; exact (neg_lt_zero.mpr zero_lt_one).trans_le (abs_nonneg _)⟩
def diagram (g : ℕ) := Equatorial.cover (function g) (regions g) (topPoint g) (bottomPoint g) (sample g)
instance (g : ℕ) : PathConnectedSpace (Affine g) := (diagram g).connected

variable (g : ℕ) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

abbrev param := roundMap p L g
abbrev Round := OpenComplement (param g p L)

private theorem staysFinite (v : Puncture.Four) : (Rim.puncture p L).symm v ≠ p := by
  have h := (Rim.puncture p L).map_target (show v ∈ (Rim.puncture p L).target by simp)
  simpa using h

def infinity : Round g p L := ⟨p,by rintro ⟨s,h⟩; exact staysFinite p L _ h⟩

private theorem inRange (v : Puncture.Four) :
    (Rim.puncture p L).symm v ∈ range (param g p L) ↔ level g v.1 = 0 ∧ v.2 = 0 := by
  let e := Rim.puncture p L
  constructor
  · rintro ⟨s,h⟩
    have hh : (s.val,0) = v := e.symm.injOn (by simp [e]) (by simp [e]) h
    rw [← hh]
    exact ⟨s.property,rfl⟩
  · rintro ⟨h,k⟩
    refine ⟨⟨v.1,h⟩,?_⟩
    apply congrArg e.symm
    exact Prod.ext rfl k.symm

/-- Inverse stereographic projection identifies the affine complement with
the round complement minus its pole. -/
def finitePart : Affine g ≃ₜ ({infinity g p L}ᶜ : Set (Round g p L)) := by
  let e := Rim.puncture p L
  have tar (v : Puncture.Four) : v ∈ e.target := by simp [e]
  have src (v : ({infinity g p L}ᶜ : Set (Round g p L))) : v.val.val ∈ e.source := by
    simp [e]
    intro h
    exact v.property (Subtype.ext h)
  refine
    { toFun := fun v => ⟨⟨e.symm v.val, ?_⟩,?_⟩
      invFun := fun v => ⟨e v.val.val,?_⟩
      left_inv := fun v => Subtype.ext (e.right_inv (tar v.val))
      right_inv := fun v => Subtype.ext (Subtype.ext (e.left_inv (src v)))
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro h
    obtain ⟨a,b⟩ := (inRange g p L _).1 h
    exact v.property.elim (fun n => n a) (fun n => n b)
  · intro h
    exact staysFinite p L _ (congrArg Subtype.val h)
  · by_contra! h
    apply v.val.property
    rw [← e.left_inv (src v)]
    exact (inRange g p L _).2 h
  · exact ((e.symm.continuousOn.comp_continuous continuous_subtype_val fun x => tar x.val).subtype_mk _).subtype_mk _
  · exact (e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) src).subtype_mk _

def toRound : C(Affine g,Round g p L) :=
  (into ({infinity g p L}ᶜ : Set (Round g p L))).comp (finitePart g p L : C(_, _))

private theorem openRound : IsOpen (range (param g p L))ᶜ := by
  have hc : Continuous (param g p L) := by
    apply (Rim.puncture p L).symm.continuousOn.comp_continuous
    · fun_prop
    · simp
  exact (isCompact_range hc).isClosed.isOpen_compl

private def poleChart : OpenPartialHomeomorph (Round g p L) Puncture.Four :=
  let W : TopologicalSpace.Opens (StandardSphere 4) := ⟨_,openRound g p L⟩
  (Rim.puncture (-p) L).subtypeRestr (s := W) ⟨infinity g p L⟩

private theorem in_poleChart : infinity g p L ∈ (poleChart g p L).source := by
  unfold poleChart
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  change p ∈ (Rim.puncture (-p) L).source
  rw [Rim.puncture_source]
  exact ne_neg_of_mem_unit_sphere ℝ p

private theorem finite_bijective (y : ({infinity g p L}ᶜ : Set (Round g p L))) :
    Function.Bijective (onLoops (into ({infinity g p L}ᶜ : Set (Round g p L))) y) := by
  letI : PathConnectedSpace ({infinity g p L}ᶜ : Set (Round g p L)) := (finitePart g p L).pathConnectedSpace
  exact Puncture.inclusion_chart (X := Round g p L) (infinity g p L) (poleChart g p L) (in_poleChart g p L) y

/-- Adjoining the pole preserves the based group by the actual inclusion,
at every finite basepoint. -/
def inclusionEquiv (x : Affine g) : Loops (Affine g) x ≃* Loops (Round g p L) (toRound g p L x) :=
  (loopEquiv (finitePart g p L).toHomotopyEquiv x).trans
    (MulEquiv.ofBijective _ (finite_bijective g p L (finitePart g p L x)))

theorem inclusion_apply (x : Affine g) (y : Loops _ x) :
    inclusionEquiv g p L x y = onLoops (toRound g p L) x y := (onLoops_comp _ _ _ _).symm

/-- A based computation in the standard round four-sphere. -/
def winding : Loops _ (toRound g p L (topPoint g).val) ≃* Multiplicative ℤ :=
  (inclusionEquiv g p L _).symm.trans
    (Equatorial.groupEquiv (function g) (regions g) (topPoint g) (bottomPoint g) (sample g))

theorem crossing : winding g p L (onLoops (toRound g p L) _ ((diagram g).stableLetter () true)) =
    Multiplicative.ofAdd 1 := by
  rw [← inclusion_apply]
  simp only [winding,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  exact Equatorial.groupEquiv_crossing ..

/-- The same vertical parallel on the actual round complement kills the
fundamental group of the entire parameter surface. -/
theorem parallel (r : Ioi (0:ℝ)) (s : surface g) (x : Loops _ s) :
    onLoops ((toRound g p L).comp (Equatorial.push (function g) (into (surface g)) r)) s x = 1 := by
  rw [onLoops_comp,Equatorial.push_trivial,map_one]

end EmbeddedSurfaces.Geometry.Seed.Complement
