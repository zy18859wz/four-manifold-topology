module

public import Brunnian.AtlasSpectrum.Models
public import Brunnian.Homology.FromFree

/-!
# Signed coordinates for the singular divisor tables

The coordinates identify the singular group with the abelianization
of a free group. The signed class of every generator agrees with its
axis. The description applies to the actual interior via its inclusion.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Integral Multiplicative

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas 4 E} {B : Atlas 4 F} {m : ℕ} {p : Fin m → ℕ}

namespace Atlas

/-- The axis information supplements the set equality. Distinct indices
have distinct signed classes, even for entries with no visible degree. -/
def Table (A : Atlas 4 E) (μ : Fin m → Singular E → Prop) (p : Fin m → ℕ) : Prop :=
  ∃ e : FreeH m ≃* Multiplicative (Singular E),
    (∀ i, μ i (e (axisClass i)).toAdd) ∧
    (∀ i v, μ i v → Signed (ofAdd v) (e (axisClass i))) ∧
    ∀ x d, (signed (e x).toAdd,d) ∈ A.cyclic ↔ axisSpectrum p x d

abbrev FaceTable (A : Atlas 4 E) (a : Fin m → V → E) (p : Fin m → ℕ) : Prop :=
  A.Table (fun i => A.FaceGenerator (a i)) p

theorem Along.table {f : C(E,F)} {a : Fin m → V → F}
    (h : A.Along B f a p) (t : B.FaceTable a p) :
    A.Table (fun i v => B.FaceGenerator (a i) (singularMap f v)) p := by
  obtain ⟨b,hb,hs,_⟩ := t
  let φ := AddEquiv.ofBijective (singularMap f) h.homology
  let e := b.trans (AddEquiv.toMultiplicative φ.symm)
  have he (w : FreeH m) : singularMap f (e w).toAdd = (b w).toAdd :=
    φ.apply_symm_apply _
  have gen (i : Fin m) : B.FaceGenerator (a i) (singularMap f (e (axisClass i)).toAdd) := by
    rw [he]
    exact hb i
  refine ⟨e,gen,?_,?_⟩
  · intro i v hv
    apply (Signed.map_iff (AddEquiv.toMultiplicative φ)).mp
    change Signed (ofAdd (singularMap f v)) (ofAdd (singularMap f (e (axisClass i)).toAdd))
    rw [he]
    exact hs i _ hv
  · intro x d
    rw [h.calculate (fun i => (e (axisClass i)).toAdd) gen]
    change (2 ≤ d ∧ ∃ i, signed (e x).toAdd = signed (e (axisClass i)).toAdd ∧ d ∣ p i) ↔ _
    exact and_congr Iff.rfl (exists_congr fun i =>
      and_congr (signed_eq_iff.trans (Signed.map_iff e)) Iff.rfl)

end Atlas

namespace Realization

variable (P : Realization A) (W : Whitney) (H : FirstHurewicz)
    {u : Fin m → V → E} {a : Fin m → V → V}

include W H in
theorem face_table (he : ∀ i, EqOn (a i) (P.point ∘ u i) seam)
    (h : MeridianFormula P.body a p) : A.FaceTable u p := by
  obtain ⟨b,hb,hx⟩ := h.1
  let e := (b.abelianizationCongr.trans (H.iso P.body)).trans (AddEquiv.toMultiplicative P.singIso)
  refine ⟨e,?_,?_,?_⟩
  · intro i
    exact (P.face_iff (he i) _).mpr ((hb i).face_generator H)
  · intro i v hv
    obtain ⟨w,rfl⟩ := P.singIso.surjective v
    exact (((P.face_iff (he i) w).mp hv).signed (hb i) H).map
      (AddEquiv.toMultiplicative P.singIso)
  · intro x d
    have k := P.mem_cyclic_iff W H (H.iso P.body (b.abelianizationCongr x)).toAdd d
    rw [Integral.mem_cyclic,ofAdd_toAdd,MulEquiv.symm_apply_apply,hx] at k
    exact k

end Realization

namespace Atlas

variable {G N : Type} [TopologicalSpace G] [TopologicalSpace N]
    {O : Atlas 4 G} {Y : Atlas 4 N}

structure LinkTables (L : A.Link B O Y (Fin m)) (p : Fin m → ℕ) : Prop extends LinkFormula L p where
  xTable : B.FaceTable L.xface p
  oTable : O.FaceTable L.oface p
  yTable : Y.FaceTable L.v p

theorem LinkTables.interior_table {L : A.Link B O Y (Fin m)} (h : LinkTables L p)
    {Z : Type} [TopologicalSpace Z] (D : Atlas 4 Z) (f : C(Z,F))
    (hf : D.Diffeomorphism B f univ B.interior) :
    D.Table (fun i v => B.FaceGenerator (L.xface i) (singularMap f v)) p :=
  (h.interior.along D f hf).table h.xTable

theorem Link.Models.tables {L : A.Link B O Y (Fin m)} {P : Realization A}
    (T : L.Models P) (W : Whitney) (H : FirstHurewicz) (C : InteriorCollar)
    (h : Spectra T.data p) : LinkTables L p :=
  ⟨(T.formula_iff W H C p).mpr (Integral.link_formula H h),
   T.exterior.face_table W H T.xface h.exterior,
   T.complement.face_table W H T.oface h.complement,
   T.surgery.face_table W H (u := L.v) (a := T.data.v) (fun _ _ _ => rfl) h.surgery⟩

end Atlas
end Brunnian.Classifying
