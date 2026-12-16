module

public import Brunnian.Cyclic.Restriction
public import Brunnian.Essential.Reduction
public import Brunnian.Algebra.Exact

/-!
# The necessary relation in Theorem 4.4

We lift the embedded compact manifold itself. Moving the entire framed
operation off this lift gives a quotient in which its fundamental group
must vanish. This is the geometric link between the definition and the
single-relator calculation. The same proof applies to the disk exteriors.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Subgroup

theorem LocalDiffOn.inside_iff {X Y : Region} {f : V → V} (h : LocalDiffOn f X Y)
    {x : V} (hx : x ∈ X) : f x ∈ int4 Y ↔ x ∈ int4 X := by
  obtain ⟨U,W,hu,hw,hxU,hd⟩ := h x hx
  have hy := hd.maps ⟨hx,hxU⟩
  have aux {A B : Region} (ho : IsOpen B) {y : V} (hb : y ∈ B) :
      ModeledAt A (plane 4) y ↔ ModeledAt (A ∩ B) (plane 4) y := by
    constructor
    · rintro ⟨P,Q,hP,hQ,hyP,g,hg⟩
      obtain ⟨R,hR,he⟩ := Morse.restrict_source hg ho
      rw [inter_right_comm A P B,inter_assoc (plane 4)] at he
      exact ⟨P,Q ∩ R,hP,hQ.inter hR,hyP,g,he⟩
    · rintro ⟨P,Q,hP,hQ,hyP,he⟩
      exact ⟨B ∩ P,Q,ho.inter hP,hQ,⟨hb,hyP⟩,by rwa [← inter_assoc]⟩
  change (f x ∈ Y ∧ ModeledAt Y (plane 4) (f x)) ↔ (x ∈ X ∧ ModeledAt X (plane 4) x)
  rw [and_iff_right hy.1, and_iff_right hx, aux hw hy.2, aux hu hxU,
    hd.modeledAt_iff ⟨hx,hxU⟩]

variable {A M N T : Four}

/-- An embedded piece in the interior with a choice of generator mapping to
the given element. The choice of whisker and of sign belongs to the witness. -/
def Carries (A M : Four) (w : M.π) : Prop :=
  ∃ (a : Emb A M) (e : Zed ≃* A.π), MapsTo a.f A.pts (int4 M.pts) ∧ a.π (e zGen) = w

namespace Carries
variable {w : M.π}

theorem map (h : Carries A M w) (D : DimensionInputs) (i : Emb M N) :
    Carries A N (i.π w) := by
  obtain ⟨a,e,ha,rfl⟩ := h
  exact ⟨i.comp a,e,(D.interior i).comp ha,rfl⟩

theorem conj (h : Carries A M w) (u : M.π) : Carries A M (u * w * u⁻¹) := by
  obtain ⟨a,e,ha,rfl⟩ := h
  exact ⟨⟨a.f,_,a.emb,a.induced.conj u⟩,e,ha,rfl⟩

theorem inv (h : Carries A M w) : Carries A M w⁻¹ := by
  obtain ⟨a,e,ha,rfl⟩ := h
  refine ⟨a,(MulEquiv.inv Zed).trans e,ha,?_⟩
  change a.π (e zGen⁻¹) = _
  rw [map_inv,map_inv]

theorem obstructs (h : Carries A M w) (no : NoEssentialJ A) (hw : w ≠ 1) : ¬ FitsJ M := by
  obtain ⟨a,e,_,rfl⟩ := h
  exact no.obstructs a ⟨e zGen,hw⟩

theorem lift (h : Carries A M w) (C : CoverInputs) (p : Cover T M) (hw : w ∈ p.π.range) :
    ∃ z : T.π, p.π z = w ∧ Carries A T z := by
  obtain ⟨a,e,hi,rfl⟩ := h
  obtain ⟨j,hj,he⟩ := C.lift p a (cyclic_range_le e a.π p.π.range hw)
  refine ⟨j.π (e zGen),DFunLike.congr_fun he _,j,e,?_,rfl⟩
  intro x hx
  apply (p.localDiff.inside_iff (j.emb.maps hx)).mp
  change (p.f ∘ j.f) x ∈ _
  rw [hj hx]
  exact hi hx

end Carries

/-- Operate away from an embedded copy. The relation here is in the group
of the *cover* and is stronger than the ambient necessary relation. -/
theorem vanishing_after_surgery (P : RestrictionInputs) (cut : ExcisionInputs)
    (hc : A.Compact) (bd : BoundaryIso A) (no : NoEssentialJ A) (ho : Orientable T.pts)
    {w y : T.π} (ha : Carries A T w) (hs : CanOperate T y) :
    w ∈ normalClosure {y} := by
  obtain ⟨a,e,hi,rfl⟩ := ha
  obtain ⟨u,hu,hx,hd⟩ := realize_outside cut P.dimension P.position a hc bd hi ho
    (fun _ : Unit => y)
  obtain ⟨Y,r,v,p,hr,hrc,s,hY⟩ := hs.at_tube P.motion (hu.emb ()) (hx ())
  have hdis : MapsTo a.f A.pts (T.pts \ (u () ∘ r) '' int4 handle) := by
    intro z hz
    refine ⟨a.emb.maps hz,?_⟩
    rintro ⟨x,hx,he⟩
    exact disjoint_left.mp (hd ()) ⟨r x,hr.maps (inside_subset hx),he⟩ ⟨z,hz,rfl⟩
  obtain ⟨q,b,_,hk,_,hb⟩ := surgery_map_away P.surgery s ((hx ()).reframe hrc) a hdis
  rw [← hk,MonoidHom.mem_ker]
  have h := no.vanishes b hY (e zGen)
  rwa [hb,MonoidHom.comp_apply] at h

/-- Necessary relation in the original group. No assumption of freeness
is needed for this part. -/
theorem necessary_relation (P : RestrictionInputs) (cut : ExcisionInputs)
    (hc : A.Compact) (bd : BoundaryIso A) (no : NoEssentialJ A) (ho : Orientable M.pts)
    {w : M.π} (ha : Carries A M w) {d : ℕ} (χ : M.π →* CyclicGroup d) (hw : χ w = 1)
    (p : Cover T M) (hp : p.π.range = χ.ker) {x : T.π} (hs : CanOperate T x) :
    w ∈ normalClosure {p.π x} := by
  have hm : w ∈ p.π.range := by rw [hp,MonoidHom.mem_ker]; exact hw
  obtain ⟨z,hz,ht⟩ := ha.lift P.covers p hm
  have h := vanishing_after_surgery P cut hc bd no (P.dimension.orientCover p ho) ht hs
  exact hz ▸ map_singleton_closure p.π h

/-- The upper bound in the exact calculation, in an arbitrary free basis.
It applies to any orientable ambient manifold carrying the indicated axis. -/
theorem spectrum_upper (P : RestrictionInputs) (cut : ExcisionInputs)
    (hc : A.Compact) (bd : BoundaryIso A) (no : NoEssentialJ A) (ho : Orientable M.pts)
    {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    (b : FreeGroup (Fin m) ≃* M.π) (ha : Carries A M (b (axisWord p)))
    {v : Group.Abelianization (FreeGroup (Fin m))} {d : ℕ}
    (h : Detects M (b.abelianizationCongr v) d) : axisSpectrum p v d := by
  obtain ⟨hd,y,χ,hy,hv,_,T,q,hq,x,hx,hs⟩ := h
  have hw : χ (b (axisWord p)) = 1 := axisWord_map_comm hm (χ.comp b.toMonoidHom)
  have rel := necessary_relation P cut hc bd no ho ha χ hw q hq hs
  rw [hx] at rel
  apply (axisSpectrum_iff_normalClosure hm hp v d).mpr
  refine ⟨hd,b.symm y,hy.coordinates b,?_,?_⟩
  · apply (Signed.map_iff b.abelianizationCongr).mp
    rwa [Group.abelianizationCongr_of,b.apply_symm_apply]
  · have hr := map_singleton_closure b.symm.toMonoidHom rel
    change b.symm (b (axisWord p)) ∈ normalClosure {b.symm (y ^ d)} at hr
    rwa [b.symm_apply_apply,map_pow] at hr

end Brunnian
