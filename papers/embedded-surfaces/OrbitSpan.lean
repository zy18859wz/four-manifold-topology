import TreeStage

/-! Connected union of a subgroup's translates of a two-edge path in a
tree. The action data determine the orbit and valence at the midpoint. -/
namespace EmbeddedSurfaces.OrbitSpan
open TauCeti TauCeti.GTree TauCeti.SerreGraph SurfaceTree MulAction
variable {G P : Type*} [Group G] [Group P] (T : GTree G) (ρ : P →* G)
    (e : Bool → T.E) (w : T.V)

/-- The two orbits of oriented half-edges and their reverses. -/
def allowed (i : T.E) : Prop := ∃ s : P, ∃ j : Bool, i = ρ s • e j ∨ i = T.rev (ρ s • e j)

theorem rev_allowed {i : T.E} (hi : allowed T ρ e i) : allowed T ρ e (T.rev i) := by
  obtain ⟨p,j,rfl|rfl⟩ := hi
  · exact ⟨p,j,Or.inr rfl⟩
  · exact ⟨p,j,Or.inl (T.rev_rev _)⟩

theorem act_allowed (p : P) {i : T.E} (hi : allowed T ρ e i) : allowed T ρ e (ρ p • i) := by
  obtain ⟨q,j,rfl|rfl⟩ := hi
  · exact ⟨p*q,j,Or.inl (by rw [map_mul,mul_smul])⟩
  · exact ⟨p*q,j,Or.inr (by simp only [map_mul,mul_smul,T.rev_smul])⟩

def Reach (a b : T.V) : Prop := ∃ p : T.Path a b, ∀ i ∈ Path.darts T.toSerreGraph p, allowed T ρ e i

theorem refl (a : T.V) : Reach T ρ e a a := ⟨.nil,by simp⟩

theorem reverse {a b : T.V} (h : Reach T ρ e a b) : Reach T ρ e b a := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.reverse,?_⟩
  intro i hi
  rw [Path.darts_reverse] at hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact rev_allowed T ρ e (hp _ (List.mem_reverse.mp hj))

theorem comp {a b c : T.V} (h : Reach T ρ e a b) (k : Reach T ρ e b c) : Reach T ρ e a c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p.comp q, fun i hi => (List.mem_append.mp (by rwa [Path.darts_comp] at hi)).elim (hp i) (hq i)⟩

theorem act (p : P) {a b : T.V} (h : Reach T ρ e a b) : Reach T ρ e (ρ p • a) (ρ p • b) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨smulPath (ρ p) q,?_⟩
  intro i hi
  rw [darts_smulPath] at hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact act_allowed T ρ e p (hq _ hj)

def movers : Subgroup P where
  carrier := {p | Reach T ρ e w (ρ p • w)}
  one_mem' := by simpa using refl T ρ e w
  mul_mem' hp hq := by
    change Reach T ρ e w _
    rw [map_mul,mul_smul]
    exact comp T ρ e hp (act T ρ e _ hq)
  inv_mem' {p} hp := by
    change Reach T ρ e w _
    have h := act T ρ e p⁻¹ (reverse T ρ e hp)
    simpa only [map_inv,inv_smul_smul] using h

theorem edge_reach (j : Bool) : Reach T ρ e (T.src (e j)) (T.tgt (e j)) := by
  refine ⟨(T.dart (e j)).toPath,?_⟩
  intro i hi
  obtain rfl : i = e j := by simpa using hi
  exact ⟨1,j,Or.inl (by rw [map_one,one_smul])⟩

theorem fixes_endpoint (tgt : ∀ j, T.tgt (e j) = w) (p : P) {i j : Bool}
    (h : ρ p • T.src (e i) = T.src (e j)) : p ∈ movers T ρ e w := by
  have first := reverse T ρ e (edge_reach T ρ e j)
  have second := act T ρ e p (edge_reach T ρ e i)
  rw [h,tgt] at second
  rw [tgt] at first
  exact comp T ρ e first second

/-- Endpoints of the whole invariant two-edge path system. -/
def vertices : Set T.V := {v | ∃ p : P, ρ p • w = v ∨ ∃ j, ρ p • T.src (e j) = v}

theorem base_vertex : w ∈ vertices T ρ e w := ⟨1,Or.inl (by rw [map_one,one_smul])⟩

theorem invariant (s : P) (v : T.V) : (ρ s • v) ∈ vertices T ρ e w ↔ v ∈ vertices T ρ e w := by
  constructor
  · rintro ⟨p,h|⟨j,h⟩⟩
    · exact ⟨s⁻¹*p,Or.inl (by rw [map_mul,map_inv,mul_smul,h,inv_smul_smul])⟩
    · exact ⟨s⁻¹*p,Or.inr ⟨j,by rw [map_mul,map_inv,mul_smul,h,inv_smul_smul]⟩⟩
  · rintro ⟨p,h|⟨j,h⟩⟩
    · exact ⟨s*p,Or.inl (by rw [map_mul,mul_smul,h])⟩
    · exact ⟨s*p,Or.inr ⟨j,by rw [map_mul,mul_smul,h]⟩⟩

theorem connected (tgt : ∀ j, T.tgt (e j) = w) (ht : movers T ρ e w = ⊤)
    (v : T.V) (hv : v ∈ vertices T ρ e w) : Reach T ρ e w v := by
  obtain ⟨p,h|⟨j,h⟩⟩ := hv
  · exact h ▸ (show p ∈ movers T ρ e w by rw [ht]; exact Subgroup.mem_top _)
  · have hmid : p ∈ movers T ρ e w := ht ▸ Subgroup.mem_top _
    have translated := act T ρ e p (reverse T ρ e (edge_reach T ρ e j))
    rw [tgt,h] at translated
    exact comp T ρ e hmid translated

theorem all_darts (tgt : ∀ j, T.tgt (e j) = w) (ht : movers T ρ e w = ⊤)
    {a b : T.V} (ha : a ∈ vertices T ρ e w) (hb : b ∈ vertices T ρ e w)
    (p : T.Path a b) (hp : Path.IsReduced T.toSerreGraph p) :
    ∀ i ∈ Path.darts T.toSerreGraph p, allowed T ρ e i := by
  obtain ⟨q,hq⟩ := comp T ρ e (reverse T ρ e (connected T ρ e w tgt ht _ ha)) (connected T ρ e w tgt ht _ hb)
  exact fun i hi => hq _ ((T.isAcyclic.darts_sublist hp q).subset hi)

theorem convex (tgt : ∀ j, T.tgt (e j) = w) (ht : movers T ρ e w = ⊤) :
    T.IsConvex (vertices T ρ e w) := by
  apply isConvex_iff.mpr
  intro a ha b hb p hp i hi
  obtain ⟨s,j,rfl|rfl⟩ := all_darts T ρ e w tgt ht ha hb p hp i hi
  · exact ⟨s,Or.inr ⟨j,(T.src_smul ..).symm⟩⟩
  · exact ⟨s,Or.inl (by rw [src_rev,T.tgt_smul,tgt])⟩

theorem orbit (types : ∀ (g : G) j, g • T.src (e j) ≠ w) (g : G) (v : (g • w) ∈ vertices T ρ e w) :
    ∃ p : P, ρ p • w = g • w := by
  obtain ⟨p,h|⟨j,h⟩⟩ := v
  · exact ⟨p,h⟩
  · exact (types (g⁻¹ * ρ p) j (by rw [mul_smul,h,inv_smul_smul])).elim

theorem outgoing_pair (tgt : ∀ j, T.tgt (e j) = w) (ht : movers T ρ e w = ⊤)
    (types : ∀ (g : G) j, g • T.src (e j) ≠ w)
    (atMid : ∀ p : P, ρ p • w = w → ∀ j, ρ p • e j = e j) :
    outgoing T (vertices T ρ e w) w = {T.rev (e false),T.rev (e true)} := by
  ext i
  constructor
  · rintro ⟨hi,hv⟩
    have ha : (T.src i) ∈ vertices T ρ e w := hi ▸ base_vertex T ρ e w
    obtain ⟨p,j,h|h⟩ := all_darts T ρ e w tgt ht ha hv (T.dart i).toPath (Path.isReduced_toPath ..) i (by simp)
    · exact (types (ρ p) j ((T.src_smul ..).symm.trans (h ▸ hi))).elim
    · rw [h,src_rev,T.tgt_smul,tgt] at hi
      rw [h,atMid p hi j]
      cases j <;> simp
  · rintro (rfl|h)
    · exact ⟨by rw [src_rev,tgt],⟨1,Or.inr ⟨false,by rw [tgt_rev,map_one,one_smul]⟩⟩⟩
    · rw [show i = T.rev (e true) from h]
      exact ⟨by rw [src_rev,tgt],⟨1,Or.inr ⟨true,by rw [tgt_rev,map_one,one_smul]⟩⟩⟩

end EmbeddedSurfaces.OrbitSpan
