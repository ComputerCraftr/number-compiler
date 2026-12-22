theory Double_Reverse_Seed196_Half
  imports Double_Reverse_Seed196_Reduction.Double_Reverse_Seed196_Reduction
begin

text \<open>The midpoint is a computed conclusion, never a supplied state.
Only this boundary crosses the session split. The checked conversion
retains the exact physical clock and refuses a nonuniform block.\<close>
local_setup \<open>fn lthy =>
  let
    val fact = Code_Simp.dynamic_conv lthy @{cterm "rail4_run 96 0 rail4_initial"}
    val _ = (case Thm.term_of (Thm.rhs_of fact) of
        Const (@{const_name Some}, _) $ buckets =>
          if length (HOLogic.dest_list buckets) = 14 then () else error "Bad midpoint shape"
      | _ => error "Midpoint was refused or not reduced")
    val _ = if null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
      then () else error "Untrusted midpoint"
  in snd (Local_Theory.note ((@{binding rail4_midpoint}, []), [fact]) lthy) end
\<close>

ML \<open>
  val checked = @{thms rail4_midpoint};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed196_Half facts";
\<close>
end
