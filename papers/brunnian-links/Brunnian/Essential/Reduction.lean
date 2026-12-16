module

public import Brunnian.Essential.Outside
public import Brunnian.Basis.FiniteCover

/-! # The finite-cover and surgery step of Theorem 2.1 -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

/-- The precise consequence of Lemma 2.2(ii) needed in this reduction.
This is a local lemma interface, discharged by the basis surgery proof. -/
def LastBasisSurgery : Prop :=
  ∀ {s n : ℕ} {X Y : Four}, IsJ s X → ∀ (i : Fin n) {u : Fin n → V → V},
    Tubes handle X.pts u → ∀ b : FreeGroup (Fin n) ≃* X.π,
    (∀ j, Represents X (u j) (b (FreeGroup.of j))) →
    ∀ {v : {j // j ≠ i} → V → V} {p : V → V},
    CircleSurgery X.pts Y.pts (fun j : {j // j ≠ i} => u j.val) v p →
    Diffeomorphic (Y.pts \ p '' (u i '' int4 handle)) handle

/-- The general mathematical inputs for the first implication. -/
structure LiftInputs : Prop where
  product : ProductInputs
  covers : CoverInputs
  hall : HallCyclic
  group : StandardFree
  morse : MorseInputs
  cut : ExcisionInputs
  dimension : DimensionInputs
  circles : RealizeCircles
  surgery : SurgeryInputs
  closed : ClosedSurgery

/-- The heart of (i) → (ii). The surgery family is indexed by the complement
of the distinguished index, so this includes the case of an empty family. -/
theorem intoHandle_of_basis (P : LiftInputs) (last : LastBasisSurgery)
    {A : Four} (hc : A.Compact) (bd : BoundaryIso A) (h : IntoJ A) : IntoHandle A := by
  obtain ⟨m,J,hJ,a,ha⟩ := h
  obtain ⟨e⟩ := bd.cyclic P.product
  obtain ⟨b₀⟩ := P.group hJ
  obtain ⟨X,p,j,n,b,i,⟨d,hp⟩,_,_,he⟩ := hall_lift P.covers P.hall b₀ a ha e
  have hX := cover_isJ P.morse p hp hJ
  have hi : MapsTo j.f A.pts (int4 X.pts) := by
    rw [show int4 X.pts = X.pts from Body.int_eq_of_closed hX.1]
    exact j.emb.maps
  obtain ⟨u,hu,hx,hd⟩ := realize_outside P.cut P.dimension P.circles j hc bd hi
    (P.dimension.jOriented hX) (fun k => b (FreeGroup.of k))
  obtain ⟨Y,v,f,hs⟩ := P.surgery.construct X (hu.subfamily {k | k ≠ i})
  obtain ⟨k,hk,hA⟩ := survive_partial P.surgery j e b i he hu hx hd hs
  exact drill_last P.surgery P.product P.closed hX.1 hu i hs k hk hA
    (last hX i hu b hx hs)

/-- The obstruction used in Sections 3 and 4. -/
def NoEssentialJ (A : Four) : Prop := ¬ IntoJ A

theorem NoEssentialJ.obstructs {A X : Four} (h : NoEssentialJ A)
    (a : Emb A X) (ha : a.Essential) : ¬ FitsJ X := by
  rintro ⟨s,J,hJ,i,hi⟩
  exact h ⟨s,J,hJ,i.comp a,i.essential_comp a hi ha⟩

theorem NoEssentialJ.vanishes {A X : Four} (h : NoEssentialJ A)
    (a : Emb A X) (hX : FitsJ X) (z : A.π) : a.π z = 1 :=
  by_contra fun he => h.obstructs a ⟨z,he⟩ hX

end Brunnian
