import TowerTorsion
import SeedDiskCentralizer

/-! Torsion-freeness of the full finite disk-knot amalgam. Reindexing and
splitting off a vertex use only the universal properties of the actual
pushouts. The zeroth stage is the common edge group. -/
noncomputable section
namespace EmbeddedSurfaces.FiniteDiskTorsion
open Monoid Monoid.PushoutI Amalgam
universe u v w

section Reindex
variable {I : Type v} {J : Type w} {C : Type*} {G : I → Type u}
  [Group C] [∀ i, Group (G i)] (φ : ∀ i, C →* G i) (e : J ≃ I)

private def reindexed (j : J) : C →* G (e j) := φ (e j)
private def forwardVertex (i : I) : G i →* PushoutI (reindexed φ e) :=
  Equiv.piCongrLeft (fun i => G i →* PushoutI (reindexed φ e)) e
    (fun j => of (φ := reindexed φ e) j) i

private theorem forward_on (j : J) : forwardVertex φ e (e j) = of (φ := reindexed φ e) j :=
  Equiv.piCongrLeft_apply_apply .. 

private def forward : PushoutI φ →* PushoutI (reindexed φ e) :=
  PushoutI.lift (forwardVertex φ e) (base _) (by
    intro i; obtain ⟨j,rfl⟩ := e.surjective i
    rw [forward_on]; exact of_comp_eq_base j)

private def backward : PushoutI (reindexed φ e) →* PushoutI φ :=
  PushoutI.lift (fun j => of (φ := φ) (e j)) (base φ) (fun j => of_comp_eq_base (e j))

theorem reindex_injective : Function.Injective (forward φ e) := by
  have h : (backward φ e).comp (forward φ e) = MonoidHom.id _ := by
    apply PushoutI.hom_ext
    · intro i; obtain ⟨j,rfl⟩ := e.surjective i
      apply MonoidHom.ext; intro x
      simp only [MonoidHom.comp_apply,MonoidHom.id_apply,forward,backward,lift_of,forward_on]
      exact lift_of (φ := reindexed φ e) _ _ _ x
    · apply MonoidHom.ext; intro c
      simp [forward,backward]
      exact lift_base (φ := reindexed φ e) _ _ _ c
  exact (show Function.LeftInverse (backward φ e) (forward φ e) from DFunLike.congr_fun h).injective
end Reindex

section Head
variable {n : ℕ} {C : Type} {G : Fin (n+1) → Type u}
  [Group C] [∀ i, Group (G i)] (φ : ∀ i, C →* G i)

private abbrev rest (j : Fin n) : C →* G j.succ := φ j.succ
private abbrev tailMap := base (rest φ)
private abbrev Binary := GroupPushout (φ 0) (tailMap φ)

private def splitVertex (i : Fin (n+1)) : G i →* Binary φ :=
  Fin.cases (left (φ 0) (tailMap φ))
    (fun j => (right (φ 0) (tailMap φ)).comp (of (φ := rest φ) j)) i

private def split : PushoutI φ →* Binary φ :=
  PushoutI.lift (splitVertex φ) ((left (φ 0) (tailMap φ)).comp (φ 0)) (by
    intro i; refine Fin.cases rfl (fun j => ?_) i
    change ((right (φ 0) (tailMap φ)).comp (of (φ := rest φ) j)).comp (rest φ j) = _
    rw [MonoidHom.comp_assoc,of_comp_eq_base]
    exact MonoidHom.ext fun z => (edge_identification (φ 0) (tailMap φ) z).symm)

private def joinTail : PushoutI (rest φ) →* PushoutI φ :=
  PushoutI.lift (fun j => of (φ := φ) j.succ) (base φ) (fun j => of_comp_eq_base j.succ)

private def join : Binary φ →* PushoutI φ :=
  Amalgam.lift (φ 0) (tailMap φ) (of (φ := φ) 0) (joinTail φ) (by
    rw [of_comp_eq_base]
    apply MonoidHom.ext; intro x
    exact (lift_base (φ := rest φ) (fun j => of (φ := φ) j.succ) (base φ) (fun j => of_comp_eq_base j.succ) x).symm)

/-- Separating the first vertex embeds the entire indexed product in the
binary product of that vertex with the remaining indexed product. -/
theorem split_injective : Function.Injective (split φ) := by
  have h : (join φ).comp (split φ) = MonoidHom.id _ := by
    apply PushoutI.hom_ext_nonempty
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply MonoidHom.ext; intro x
      simp [join,split,splitVertex]
    · apply MonoidHom.ext; intro x
      simp [join,split,splitVertex,joinTail]
  exact (show Function.LeftInverse (join φ) (split φ) from DFunLike.congr_fun h).injective
end Head

private theorem finiteOrdinal (n : ℕ) {C : Type} [Group C] [IsMulTorsionFree C]
    {G : Fin n → Type u} [∀ i, Group (G i)] [∀ i, IsMulTorsionFree (G i)]
    (φ : ∀ i, C →* G i) (hφ : ∀ i, Function.Injective (φ i)) : IsMulTorsionFree (PushoutI φ) := by
  induction n with
  | zero =>
    let f : PushoutI φ →* C := PushoutI.lift (fun i => i.elim0) (MonoidHom.id C) (fun i => i.elim0)
    have h : (base φ).comp f = MonoidHom.id _ := by
      apply PushoutI.hom_ext (fun i => i.elim0)
      apply MonoidHom.ext; intro c; simp [f]
    exact Function.Injective.isMulTorsionFree f
      (show Function.LeftInverse (base φ) f from DFunLike.congr_fun h).injective
  | succ n ih =>
    let _ : IsMulTorsionFree (PushoutI (rest φ)) := ih (rest φ) (fun j => hφ j.succ)
    let _ : IsMulTorsionFree (Binary φ) := TowerTorsion.amalgam (φ 0) (tailMap φ) (hφ 0)
      (base_injective (fun j => hφ j.succ))
    exact Function.Injective.isMulTorsionFree _ (split_injective φ)

/-- An indexed amalgam of finitely many torsion-free groups over a torsion-free
common group is torsion-free when each edge homomorphism is injective. -/
theorem finiteAmalgam {I : Type v} [Finite I] {C : Type} [Group C] [IsMulTorsionFree C]
    {G : I → Type u} [∀ i, Group (G i)] [∀ i, IsMulTorsionFree (G i)]
    (φ : ∀ i, C →* G i) (hφ : ∀ i, Function.Injective (φ i)) : IsMulTorsionFree (PushoutI φ) := by
  letI := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let _ : IsMulTorsionFree (PushoutI (reindexed φ e)) :=
    finiteOrdinal _ (reindexed φ e) fun j => hφ (e j)
  exact Function.Injective.isMulTorsionFree _ (reindex_injective φ e)

/-- Torsion-freeness of the common-meridian pushout of the actual finite family
of disk knot factors, including the empty family. -/
theorem ambient {I : Type v} [Finite I] {K : I → Type u} [∀ i, Group (K i)]
    [∀ i, IsMulTorsionFree (K i)] (a : ∀ i, Alexander.Marking (K i)) :
    IsMulTorsionFree (SeedDiskCentralizer.Ambient a) :=
  finiteAmalgam (SeedDiskCentralizer.edge a) fun i =>
    (show Function.LeftInverse (a i).character (SeedDiskCentralizer.edge a i) from
      Alexander.character_powers (a i)).injective

#print axioms reindex_injective
#print axioms split_injective
#print axioms finiteAmalgam
#print axioms ambient
end EmbeddedSurfaces.FiniteDiskTorsion
