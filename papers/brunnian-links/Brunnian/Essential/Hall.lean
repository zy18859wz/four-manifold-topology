module

public import Brunnian.Geometry.SurgeryGroup

/-!
# Promoting an essential embedding to a basis element in a finite cover

Only the cyclic-subgroup case of Marshall Hall's theorem is needed. It is
stated for any group equipped with a finite free basis. All lifting and
generator identifications below retain a choice of base path.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

theorem zGen_pow (z : Zed) : zGen ^ z.toAdd = z := by
  simp [zGen, ← ofAdd_zsmul]

theorem zGen_ne : zGen ≠ 1 := by
  intro h
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd h)

theorem cyclic_generated {G : Type} [Group G] (e : Zed ≃* G) (x : G) :
    ∃ k : ℤ, e zGen ^ k = x :=
  ⟨(e.symm x).toAdd, by rw [← map_zpow, zGen_pow, e.apply_symm_apply]⟩

theorem cyclic_ext {G H : Type} [Group G] [Group H] (e : Zed ≃* G)
    {f g : G →* H} (he : f (e zGen) = g (e zGen)) : f = g := by
  apply MonoidHom.ext
  intro x
  obtain ⟨n,rfl⟩ := cyclic_generated e x
  rw [map_zpow, map_zpow, he]

theorem Emb.Essential.generator {A Y : Four} {a : Emb A Y} (ha : a.Essential)
    (e : Zed ≃* A.π) : a.π (e zGen) ≠ 1 := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨n,rfl⟩ := cyclic_generated e x
  intro h
  exact hx (by rw [map_zpow, h, one_zpow])

/-- Marshall Hall, in its cyclic free-factor formulation
(Stallings, *Topology of finite graphs*, Corollary 6.3). -/
def HallCyclic : Prop :=
  ∀ {G : Type} [Group G] {m : ℕ}, (FreeGroup (Fin m) ≃* G) →
    ∀ w : G, w ≠ 1 → ∃ H : Subgroup G, H.FiniteIndex ∧
      ∃ (s : ℕ) (b : FreeGroup (Fin s) ≃* H) (i : Fin s), (b (FreeGroup.of i)).val = w

/-- Van Kampen for a connected sum along three-spheres. -/
def StandardFree : Prop :=
  ∀ {m : ℕ} {X : Four}, IsJ m X → Nonempty (FreeGroup (Fin m) ≃* X.π)

/-- The full image of a cyclic group lies in every subgroup containing the
image of its chosen generator. -/
theorem cyclic_range_le {A G : Type} [Group A] [Group G]
    (e : Zed ≃* A) (a : A →* G) (H : Subgroup G) (h : a (e zGen) ∈ H) : a.range ≤ H := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨n,rfl⟩ := cyclic_generated e x
  rw [map_zpow]
  exact H.zpow_mem h n

/-- Lift into a finite cover with the image of the specified generator in
a specified free basis. No cover recognition theorem is used in this step. -/
theorem hall_lift (C : CoverInputs) (hall : HallCyclic)
    {m : ℕ} {A Y : Four} (basis : FreeGroup (Fin m) ≃* Y.π) (a : Emb A Y)
    (ha : a.Essential) (e : Zed ≃* A.π) :
    ∃ (X : Four) (p : Cover X Y) (j : Emb A X) (s : ℕ) (b : FreeGroup (Fin s) ≃* X.π)
      (i : Fin s), p.FinitelySheeted ∧ EqOn (p.f ∘ j.f) a.f A.pts ∧
      p.π.comp j.π = a.π ∧ j.π (e zGen) = b (FreeGroup.of i) := by
  obtain ⟨H, hH, s, b, i, hi⟩ := hall basis (a.π (e zGen)) (ha.generator e)
  obtain ⟨X,p,hp,hr⟩ := C.classify Y H hH
  subst H
  have hsub : a.π.range ≤ p.π.range :=
    cyclic_range_le e a.π p.π.range (hi ▸ (b (FreeGroup.of i)).property)
  obtain ⟨j,hj,he⟩ := C.lift p a hsub
  let t := MonoidHom.ofInjective (C.injective p)
  refine ⟨X,p,j,s,b.trans t.symm,i,hp,hj,he, (C.injective p) ?_⟩
  change p.π.comp j.π (e zGen) = p.π (t.symm (b (FreeGroup.of i)))
  rw [he, ← hi]
  exact (MonoidHom.apply_ofInjective_symm (C.injective p) _).symm

/-- Condition (i) in Theorem 2.1. The smooth embedding need only be essential. -/
def IntoJ (A : Four) : Prop :=
  ∃ (m : ℕ) (J : Four), IsJ m J ∧ ∃ a : Emb A J, a.Essential

/-- Collar compression followed by the product inclusion proves (iii) → (i). -/
theorem intoJ_of_standardInterior (P : ProductInputs)
    {A : Four} (bd : BoundaryIso A) (h : Diffeomorphic (int4 A.pts) cylinder) :
    IntoJ A := by
  obtain ⟨I,_,r,hI,_,_,hr⟩ := P.collar A
  obtain ⟨C,J,j,hC,hJ,cl,hj⟩ := P.product
  have hh : Diffeomorphic I.pts C.pts := by rw [hI,hC]; exact h
  obtain ⟨f,_,hf⟩ := Emb.of_diffeomorphic I C hh
  have hj1 : IsJ 1 J := by
    obtain ⟨S, hS, hcl, hs⟩ := P.sphereUnit J cl
    refine ⟨cl, S, hcl, ?_, ?_⟩
    · change Diffeomorphic (sphere 4) S.pts
      rw [hS]
    · rw [← hJ]
      exact hs
  obtain ⟨e⟩ := bd.cyclic P
  have ne : e zGen ≠ 1 := fun he => zGen_ne (e.injective (he.trans (map_one e).symm))
  exact ⟨1,J,hj1,j.comp (f.comp r),e zGen,
    fun he => ne ((hj.1.comp (hf.1.comp hr.1)) (he.trans (map_one (j.comp (f.comp r)).π).symm))⟩

end Brunnian
