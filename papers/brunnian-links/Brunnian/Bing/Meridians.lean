module

public import Brunnian.Bing.Subdivision
public import Brunnian.Bing.Bicollars
public import Brunnian.Links.Shrink
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.Group.Int.Units

/-!
# Identifying the cut generators as based meridians

Shrink a meridian tube away from all the other spanning balls. Its
peripheral group now lies, up to basing, in the cyclic subgroup of
the corresponding cut generator. Pairing with the homomorphism that
sends each original free meridian to 1 in ℤ forces the exponent to be
1 or −1. Thus each new generator is itself a meridian with one of the
two orientations.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function CategoryTheory KnotUnits

variable {X : Four} {u : V → V} {x : X.π}

theorem meridian_inv (h : Meridian X u x) : Meridian X u x⁻¹ := by
  obtain ⟨D,j,e,hD,hj,rfl⟩ := h
  exact ⟨D,j,(MulEquiv.inv Zed).trans e,hD,hj,by simp⟩

theorem meridian_conj (h : Meridian X u x) (g : X.π) : Meridian X u (g*x*g⁻¹) := by
  obtain ⟨D,j,e,hD,hj,rfl⟩ := h
  exact ⟨D,⟨j.f,_,j.emb,j.induced.conj g⟩,e,hD,hj,rfl⟩

theorem meridian_power (h : Meridian X u x) (g w : X.π)
    (χ : X.π →* Zed) (hx : χ x = zGen)
    {n : ℤ} (e : g ^ n = w * x * w⁻¹) : Meridian X u g := by
  have eq := congrArg χ e
  rw [map_zpow,map_mul,map_mul,map_inv,hx,mul_comm (χ w),mul_inv_cancel_right] at eq
  have he : (χ g).toAdd * n = 1 := (Int.toAdd_zpow (χ g) n).symm.trans
    (congrArg Multiplicative.toAdd eq)
  have hn : n ∣ 1 := ⟨_,he.symm.trans (mul_comm _ _)⟩
  have hw := meridian_conj h w
  rw [← e] at hw
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hn) with rfl|rfl
  · simpa using hw
  · simpa using meridian_inv hw

theorem peripheral_power (h : Meridian X u x) (δ : Basings X) (A : Set X.pts)
    (g : X.π) (sub : ∀ z ∈ seam, ∀ y : X.pts, y.val = u z → y ∈ A)
    (loops : ∀ y : X.pts, ∀ p : Path y y, range p ⊆ A → ∃ n : ℤ, g ^ n = basedPath δ p) :
    ∃ (n : ℤ) (w : X.π), g ^ n = w * x * w⁻¹ := by
  obtain ⟨D,j,e,hD,hj,rfl⟩ := h
  let F := j.emb.map
  let ψ : D.π →* X.π :=
    (δ (F D.base)).conj.toMonoidHom.comp ((FundamentalGroupoid.map F).mapEnd D.obj)
  have i : Induces D X j.f ψ := ⟨F,fun _ => rfl,δ (F D.base),fun _ => rfl⟩
  obtain ⟨w,hw⟩ := j.induced.conjugate i
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (e zGen).asHom
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = e zGen := by
    apply End.ext
    exact hp
  have ha : range (p.map F.continuous) ⊆ A := by
    rintro _ ⟨t,rfl⟩
    have z := hD.le (p t).property
    exact sub _ z _ (hj z)
  obtain ⟨n,hn⟩ := loops _ _ ha
  refine ⟨n,w,?_⟩
  rw [← hw,← he]
  exact hn

variable {ι : Type} [Finite ι] {L : LinkData ι} {B : ι → Region} {F : ι → V → ℝ}
    {N : ι → Set L.O.pts} {δ : Basings L.O} {g : ι → L.O.π}

/-- Shrink to avoid the other balls, without requiring the tube to
be in any particular position relative to its own spanning ball. -/
theorem Bicollars.dual_meridian (H : Bicollars L.O B F N)
    (simple : IsSimplyConnected (outside L.O B)) (closed : ∀ i, IsClosed (B i))
    (r : (H.cover simple closed).Reads δ g) (S : LinkShapes)
    (apart : Pairwise fun i j => Disjoint (B i) (B j))
    (link : ∀ i, L.L i ⊆ B i) (b : FreeGroup ι ≃* L.O.π) (hb : MeridianBasis L.O L.u b)
    (i : ι) : Meridian L.O (L.u i) (g i) := by
  let A := ⋃ j : {j // j ≠ i}, B j
  have ca : IsClosed A := isClosed_iUnion_of_finite (fun j => closed j)
  have da : Disjoint (L.u i '' belt) A := by
    apply disjoint_left.mpr
    intro x hx he
    obtain ⟨j,hj⟩ := mem_iUnion.mp he
    exact disjoint_left.mp (apart j.property) hj (link i hx)
  obtain ⟨t,hp,ht,hd⟩ := Radial.radius S (L.tubes.emb i) ca da
  have sub : ∀ z ∈ seam, ∀ y : L.O.pts, y.val = (L.u i ∘ Radial.shrink t) z →
      y ∈ outside L.O B ∪ N i := by
    intro z hz y he
    apply H.two_sets
    intro j hj e
    exact disjoint_left.mp hd ⟨z,seam_subset_cap hz,he.symm⟩ (mem_iUnion.mpr ⟨⟨j,hj⟩,e⟩)
  obtain ⟨n,w,h⟩ := peripheral_power (L.parallel_meridian i (hb i) hp ht) δ _ (g i) sub
    (fun _ p hc => r.one_label i p hc)
  let χ := (FreeGroup.lift (fun _ : ι => zGen)).comp b.symm.toMonoidHom
  apply meridian_power (hb i) (g i) w χ _ h
  simp [χ]

end Brunnian.Bing
