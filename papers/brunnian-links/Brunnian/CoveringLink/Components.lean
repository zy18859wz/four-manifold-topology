module

public import Brunnian.CoveringLink.Obstruction

/-!
# Individual two-knots in the two-component case

The subgroup calculation is applied to the inclusion of the actual
singleton exterior, then passed to the open complement. Its group is
computed separately from the smooth obstruction.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits CoverGroups

variable {ι : Type} {L : ι → Region} {s : Bool}

def Unlinked (s : Bool) (L : ι → Region) : Prop :=
  ∃ U, Spanned U (sphere 4) ∧ Isotopic s (sphere 4) ∅ L U

theorem Unlinked.reindex (h : Unlinked s L) {κ : Type} {f : κ → ι} (hf : Injective f) :
    Unlinked s (L ∘ f) := by
  obtain ⟨U,hu,e⟩ := h
  exact ⟨_,hu.reindex hf,e.reindex f⟩

theorem Unlinked.component (h : Unlinked s L) (i : ι) :
    Unlinked s (fun _ : Unit => L i) :=
  h.reindex (f := fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _)

theorem unlinked_iff (hs : ∀ i, L i ⊆ sphere 4) :
    Unlinked true L ↔ Spanned L (sphere 4) :=
  ⟨fun ⟨_,hu,e⟩ => hu.via_isotopy (e.symm (empty_subset _) hs),
    fun h => ⟨L,h,.refl _ _ _ _⟩⟩

/-- Conditions on the single component expressed with the actual set of
points of the open complement, without a meridian marking. -/
structure ExoticComponent (L : Region) : Prop where
  sphereImage : Diffeomorphic (sphere 2) L
  topological : Unlinked false (fun _ : Unit => L)
  knotted : ¬ Unlinked true (fun _ : Unit => L)
  group : ∃ O : Four, O.pts = sphere 4 \ L ∧ Nonempty (O.π ≃* Zed)
  nonstandard : ¬ Diffeomorphic (sphere 4 \ L) cylinder

theorem exotic_singleton {t : ι} {D : LinkData ↥({t} : Set ι)}
    (P : RecognitionInputs) (h : Excluded D) (hb : D.HasBasis)
    (hl : D.L = fun _ => L t) (ht : Unlinked false L) :
    ExoticComponent (L t) := by
  let k : ↥({t} : Set ι) := ⟨t,rfl⟩
  have sub : L t ⊆ sphere 4 := by rw [← show D.L k = L t from congrFun hl k]; exact D.subset k
  have op : D.O.pts = sphere 4 \ L t := by
    rw [D.open_eq,hl,iUnion_const]
  obtain ⟨b,_⟩ := D.open_basis P.link P.shapes.capFace hb
  have hs := (D.system P.basis.belt_model).spheres k
  rw [hl] at hs
  refine ⟨hs,ht.component t,?_,⟨D.O,op,⟨b.symm.trans FreeGroup.mulEquivIntOfUnique⟩⟩,?_⟩
  · intro hu
    have a := (unlinked_iff (fun _ : Unit => sub)).mp hu
    apply h.not_spanned P
    rw [hl]
    exact a.reindex (e := fun _ => ()) (fun _ _ _ => Subsingleton.elim _ _)
  · rw [← op]
    exact fun e => h.complement (FitsJ.of_cylinder P.product e)

theorem BranchedLink.component_knots {d : ℕ} [NeZero d] {p : Fin 2 → ℕ}
    {i : Fin 2} {D : LinkData (Fin 2)} {b : FreeGroup (Fin 2) ≃* D.X.π}
    (B : BranchedLink D b i d) (R : RecognitionInputs)
    (hp : ∀ k, 0 < p k) {A : Four} (no : NoEssentialJ A)
    (ha : IncludedGenerator A D.X (b (axisWord p)))
    (ht : Unlinked false B.Λ.L) (h : ¬d ∣ p i) (t : SheetLabel i d) :
    ExoticComponent (B.Λ.L t) := by
  obtain ⟨C,e⟩ := B.Λ.sublink R.link {t}
  obtain ⟨hn,hb⟩ := B.deletion_exclude R le_rfl no ha (C := C) (congrFun e)
    t.1 (retain_singleton_axis_ne hp t h)
  refine exotic_singleton R hn hb ?_ ht
  funext j
  have he : j.val = t := j.property
  rw [LinkData.L,e]
  exact congrArg B.Λ.L he

end Brunnian
