(* One publisher for independently budgeted groups of actual Level1 rows. *)
structure Comma_B32_Level1_Publisher =
struct
  fun publish session cid binding lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val owner = Comma_B32_Level1_Issuer.make ctxt session
        @{thm comma_guarded_b32_seed_level_zero} @{thm comma_guarded_b32_level_0}
        @{thm comma_b32_level0_receiver_vector_def}
      val result = Comma_Proof_Profile.semantic_scope session "sparse-dyadic" (SOME cid) NONE
        "level1-row" (fn _ => #row owner
          @{thms comma_guarded_b32_level1_all_lookups comma_guarded_b32_level1_rotations_0
            comma_guarded_b32_level1_rotations_1} cid)
      val (_,next) = Local_Theory.note ((Binding.name binding,[]),[result]) lthy
    in next end
end
