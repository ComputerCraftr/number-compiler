theory Comma_Source20_Symbolic_Packets
  imports Comma_Symbolic_N2_First_Round.Comma_Symbolic_Entry_Receipt_Chain
    Comma_Symbolic_N2_First_Round.Comma_Symbolic_N2_First_Sector
begin

ML_file "source20_packets.ML"

local_setup \<open>
  fn lthy =>
  let
    val ctxt = lthy
    fun num n = Int.toString n
    fun entry (f,d,x) = "Comma_Entry " ^ num f ^ " " ^ num d ^ " " ^ num x
    fun packet (p,f,x,e,h,k,t,period,cycle,digit,residual,remainder,next) =
      let
        val move = (case next of SOME v => "Comma_Next (" ^ entry v ^ ")"
          | NONE => "Comma_Fork 2 0")
        val prop = Syntax.read_prop ctxt ("comma_source_first_sector " ^ num f ^ " " ^
          num p ^ " 0 " ^ num x ^ " = (" ^ num e ^ "," ^ num t ^ "," ^ move ^ ")")
        val th = Goal.prove ctxt [] [] prop (fn {context,...} =>
          Comma_N2_Packet.certify context {sector=f,phase=p,offset=x,headroom=h,
            near_steps=k,terminal=t,period=period,cycle=cycle,digit=digit,
            residual=residual,remainder=remainder})
      in th end
    val packets = map packet Comma_Source20_Packets.rows
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_source20_scalar_packets", []), packets) lthy
  in lthy' end
\<close>


ML \<open>
  val checked = @{thms comma_source20_scalar_packets};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Source20 scalar sector receipts" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Source20 scalar sector receipts" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
