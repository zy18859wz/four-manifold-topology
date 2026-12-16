module

public import Brunnian.CoveringLink.Unknot
public import Brunnian.CoveringLink.Smooth
public import Brunnian.Branched.Spans

/-!
# Lifting the comparison over all the pattern components

The permutation is recovered from uniqueness of lift on each product
tube. Thus no compatibility of arbitrarily chosen labelings on the two
sides is imposed on the theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits CoverGroups

variable {ι : Type} [DecidableEq ι] {U D : LinkData ι}
    {b : FreeGroup ι ≃* U.X.π} {c : FreeGroup ι ≃* D.X.π}
    {i : ι} {d : ℕ} [NeZero d] {g : V → V}

structure LiftComparison (C : BranchedLink U b i d) (B : BranchedLink D c i d)
    (g : V → V) where
  G : V → V
  top : TopIso G (sphere 4) (sphere 4)
  project : EqOn (B.q ∘ G) (g ∘ C.q) (sphere 4)
  branch : EqOn (G ∘ C.F.u none) (B.F.u none) cap
  σ : Equiv.Perm (SheetLabel i d)
  label : ∀ t, (σ t).2 = t.2
  normal : ∀ t, EqOn (G ∘ C.Λ.u t) (B.Λ.u (σ t)) cap

namespace LiftComparison

variable {C : BranchedLink U b i d} {B : BranchedLink D c i d}

theorem exists_of_charts [Finite ι] (P : Branched.Inputs) (C : BranchedLink U b i d)
    (B : BranchedLink D c i d) (hE : Diffeomorphic (sphere 4 \ U.u i '' int4 cap) handle)
    (hg : TopIso g (sphere 4) (sphere 4)) (hm : ∀ k, EqOn (g ∘ U.u k) (D.u k) cap) :
    Nonempty (LiftComparison C B g) := by
  obtain ⟨G,hG,hp,hv⟩ := C.model.lift_homeo P B.model hE hg (hm i)
  have ha := C.model.lift_away hG hv
  obtain ⟨A,hA,_⟩ := P.capBody
  have hc : IsConnected cap := hA ▸ A.isConnected
  obtain ⟨z,hz⟩ := hc.nonempty
  have get (t : SheetLabel i d) : ∃ s : SheetLabel i d,
      s.2 = t.2 ∧ EqOn (G ∘ C.Λ.u t) (B.Λ.u s) cap := by
    have he : EqOn (B.q ∘ (G ∘ C.Λ.u t)) (D.u t.2.val) cap := by
      intro x hx
      exact (hp (C.Λ.tubes.maps t hx)).trans
        ((congrArg g (C.tubes.formula t x hx)).trans (hm _ hx))
    obtain ⟨j,w,hw,heq⟩ := (B.tubes.full t.2 _ (hG.maps (C.Λ.tubes.maps t hz))).mp
      ⟨z,hz,(he hz).symm⟩
    have h := (D.tubes.emb t.2.val).inj hw hz
      ((B.tubes.formula (j,t.2) w hw).symm.trans ((congrArg B.q heq).trans (he hz)))
    subst w
    refine ⟨(j,t.2),rfl,B.model.away.unique hc.isPreconnected
      (ha.maps.comp (C.away t).maps) (B.away _).maps
      (ha.continuous.comp (C.away t).smooth.continuousOn (C.away t).maps)
      (B.away _).smooth.continuousOn ?_ hz heq.symm⟩
    exact fun x hx => (he hx).trans (B.tubes.formula (j,t.2) x hx).symm
  choose f hf hn using get
  have hi : Injective f := by
    intro s t e
    by_contra h
    have he := hG.inj (C.Λ.tubes.maps s hz) (C.Λ.tubes.maps t hz)
      ((hn s hz).trans ((congrArg (fun k => B.Λ.u k z) e).trans (hn t hz).symm))
    exact disjoint_left.mp (C.Λ.tubes.disjoint h) ⟨z,hz,he⟩ ⟨z,hz,rfl⟩
  exact ⟨G,hG,hp,hv,Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf,hn⟩

variable (F : LiftComparison C B g)

def reference : SheetLabel i d → Region := C.Λ.L ∘ F.σ.symm

theorem components (t : SheetLabel i d) : F.G '' C.Λ.L t = B.Λ.L (F.σ t) := by
  rw [LinkData.L,← image_comp]
  exact image_congr ((F.normal t).mono belt_subset_cap)

theorem correspond (t : SheetLabel i d) : F.G '' F.reference t = B.Λ.L t := by
  rw [reference,comp_apply,F.components,F.σ.apply_symm_apply]

theorem unlink (P : Branched.Inputs) (h : Spanned U.L (sphere 4)) :
    Spanned F.reference (sphere 4) :=
  (C.spanned P h).reindex F.σ.symm.injective

theorem isotopy [Finite ι] (P : Branched.Inputs) (Q : SatelliteInputs)
    (h : Spanned U.L (sphere 4)) : Isotopic false (sphere 4) ∅ B.Λ.L F.reference := by
  have h₁ := (Partner.emb_region C.model.lift).comp NormalChart.small_emb
  have h₂ := (Partner.emb_region B.model.lift).comp NormalChart.small_emb
  have he : IsEmb (F.G ∘ C.F.u none ∘ NormalChart.small) (disk 4) (sphere 4) :=
    h₂.congr (fun _ hz => F.branch (NormalChart.small_emb.maps hz))
  exact F.top.unlink Q.round Q.disks Q.unlink h₁ he (F.unlink P h) F.correspond

theorem transport {X : Region} (h : Spanned C.Λ.L X) (he : IsEmb F.G X (sphere 4)) :
    Spanned B.Λ.L (sphere 4) :=
  (h.reindex F.σ.symm.injective).map he F.correspond

end LiftComparison

variable {M : Four} {K : Tubed M} {w : FreeGroup ι}

/-- A comparison for any prescribed pair of branched covers. -/
theorem Satellite.lift_comparison [Finite ι] (S : Satellite K w U D)
    (P : Branched.Inputs) (R : RecognitionInputs) (Q : SatelliteInputs)
    (hc : Nonempty (K.ext.π ≃* Zed)) (C : BranchedLink U b i d) (B : BranchedLink D c i d) :
    ∃ g, S.Matches g ∧ Nonempty (LiftComparison C B g) := by
  obtain ⟨g,hg⟩ := S.top_map Q.axis Q.top hc
  exact ⟨g,hg,LiftComparison.exists_of_charts P C B (S.unlink.handle R i)
    hg.top (hg.tube Q.axis.shapes.capFace)⟩

end Brunnian
