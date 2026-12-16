package rvspeccore.core

import chisel3._
import chiseltest._
import org.scalatest.flatspec.AnyFlatSpec
import rvspeccore.checker.RVC

/** Checks architectural effects, including the destination GPR, on CSR faults. */
class CSRAccessRegressionSpec extends AnyFlatSpec with ChiselScalatestTester {
  private class AccessHarness extends Module {
    implicit val config: RVConfig = RVConfig(
      "XLEN" -> 64, "extensions" -> Seq("Zicsr", "S", "U"),
      "functions" -> Seq("Privileged"))
    val io = IO(new Bundle {
      val instruction = Input(UInt(32.W))
      val mode = Input(UInt(2.W))
      val exception = Output(Bool())
      val cause = Output(UInt(64.W))
      val target = Output(UInt(64.W))
      val destination = Output(UInt(64.W))
    })
    val core = Module(new RiscvTrans())
    core.io.now := State.wireInit()
    core.io.now.privilege.mode := io.mode
    core.io.now.privilege.csr.mscratch := "h55".U
    core.io.now.reg(1) := "h0f".U
    core.io.now.reg(2) := "h777".U
    core.io.valid := true.B
    core.io.inst := io.instruction
    core.io.mem.read.data := 0.U
    io.exception := core.io.commit.exception
    io.cause := core.io.event.cause
    io.target := core.io.next.privilege.csr.mscratch
    io.destination := core.io.next.reg(2)
  }

  behavior of "CSR access permissions"
  it should "suppress faulting CSR and GPR effects while preserving legal accesses" in {
    test(new AccessHarness) { c =>
      val cases = Seq(1 -> 1, 2 -> 1, 3 -> 1, 5 -> 1, 6 -> 1, 7 -> 1,
        1 -> 0, 2 -> 0, 3 -> 0, 5 -> 0, 6 -> 0, 7 -> 0)
      def instruction(address: Int, function: Int, source: Int): BigInt =
        (BigInt(address) << 20) | (BigInt(source) << 15) |
          (BigInt(function) << 12) | (BigInt(2) << 7) | 0x73
      for ((function, source) <- cases) {
        for (mode <- Seq(0, 1)) {
          c.io.mode.poke(mode.U)
          c.io.instruction.poke(instruction(0x340, function, source).U)
          c.clock.step()
          c.io.exception.expect(true.B)
          c.io.cause.expect(2.U)
          c.io.target.expect(0x55.U)
          c.io.destination.expect(0x777.U)
        }
        c.io.mode.poke(3.U)
        c.io.instruction.poke(instruction(0x340, function, source).U)
        c.clock.step()
        val operand = if (source == 0) 0 else if (function >= 5) source else 0x0f
        val value = (function & 3) match {
          case 1 => operand
          case 2 => 0x55 | operand
          case 3 => 0x55 & ~operand
        }
        c.io.exception.expect(false.B)
        c.io.target.expect(value.U)
        c.io.destination.expect(0x55.U)
        c.io.instruction.poke(instruction(0x7ff, function, source).U)
        c.clock.step()
        c.io.exception.expect(true.B)
        c.io.cause.expect(2.U)
        c.io.target.expect(0x55.U)
        c.io.destination.expect(0x777.U)
      }
    }
  }

  it should "include compressed NOP and EBREAK in the formal instruction domain" in {
    class DomainHarness extends Module {
      val instruction = IO(Input(UInt(32.W)))
      val accepted = IO(Output(Bool()))
      accepted := RVC(instruction)(64)
    }
    test(new DomainHarness) { c =>
      for (instruction <- Seq(0x0001, 0x9002)) {
        c.instruction.poke(instruction.U)
        c.clock.step()
        c.accepted.expect(true.B)
      }
      c.instruction.poke(0x006b.U) // custom NutCore TRAP stays outside IMC
      c.clock.step()
      c.accepted.expect(false.B)
    }
  }
}
