module
import Turing.SetTheory.Embeddings.ClassGraph

set_option warningAsError true in
assert_not_imported Turing.SetTheory.Embeddings.SetGraph

open Turing.SetTheory.Embeddings

example {V : Type u} {E G : V → V → Prop} {source target : V → Prop}
    (j : ClassGraphEmbedding E source target G) {a b : V} (edge : G a b) : target b :=
  j.image_mem edge
