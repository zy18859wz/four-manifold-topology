import EmbeddedSurfaces.Algebra.HNNLongitude

namespace EmbeddedSurfaces.HNNLongitude
variable {R G : Type*} [Group R] [Group G] (c : Cut R)
  (f g : c.extension →* G) (z : G)

/-- The two generator equations of a geometric insertion determine the
whole homomorphism. The HNN relation itself proves the needed commutation. -/
theorem identified_insert (vertex : ∀ v, g (HNNExtension.of v)=f (HNNExtension.of v))
    (letter : g HNNExtension.t=f HNNExtension.t*z) :
    ∃ hz : Commute z (f (HNNExtension.of c.plus)), g=insert c f z hz := by
  let a : Subgroup.zpowers c.plus := ⟨c.plus,Subgroup.mem_zpowers _⟩
  have rel := HNNExtension.t_mul_of (φ:=c.glue) a
  have first := congrArg f rel
  have second := congrArg g rel
  simp only [map_mul,vertex,letter] at first second
  have comm : Commute z (f (HNNExtension.of c.plus)) := by
    apply mul_left_cancel (a:=f HNNExtension.t)
    change f HNNExtension.t*(z*f (HNNExtension.of (a:R)))=f HNNExtension.t*(f (HNNExtension.of (a:R))*z)
    rw [←mul_assoc,second,←mul_assoc,←first,mul_assoc]
  refine ⟨comm,HNNExtension.hom_ext ?_ ?_⟩
  · exact MonoidHom.ext fun v => (vertex v).trans (insert_vertex c f z comm v).symm
  · exact letter.trans (insert_crossing c f z comm).symm
end EmbeddedSurfaces.HNNLongitude
#print axioms EmbeddedSurfaces.HNNLongitude.identified_insert
