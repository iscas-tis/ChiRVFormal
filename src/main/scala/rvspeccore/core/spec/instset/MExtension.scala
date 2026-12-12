package rvspeccore.core.spec.instset

import chisel3._
import chisel3.util._

import rvspeccore.core.BaseCore
import rvspeccore.core.spec._
import rvspeccore.core.tool.BitTool._
import rvspeccore.core.tool.CheckTool
import rvspeccore.core.spec.instset.SizeOp.w

/** “M” Standard Extension Instructions
  *
  *   - riscv-spec-20191213
  *   - Chapter 24: RV32/64G Instruction Set Listings
  *     - Table 24.2: Instruction listing for RISC-V
  */
trait MExtensionInsts {
  // - RV32M Standard Extension
  val MUL    = Inst("MUL", "b0000001_?????_?????_000_?????_0110011")
  val MULH   = Inst("MULH", "b0000001_?????_?????_001_?????_0110011")
  val MULHSU = Inst("MULHSU", "b0000001_?????_?????_010_?????_0110011")
  val MULHU  = Inst("MULHU", "b0000001_?????_?????_011_?????_0110011")
  val DIV    = Inst("DIV", "b0000001_?????_?????_100_?????_0110011")
  val DIVU   = Inst("DIVU", "b0000001_?????_?????_101_?????_0110011")
  val REM    = Inst("REM", "b0000001_?????_?????_110_?????_0110011")
  val REMU   = Inst("REMU", "b0000001_?????_?????_111_?????_0110011")

  // - RV64M Standard Extension (in addition to RV32M)
  val MULW  = Inst("MULW", "b0000001_?????_?????_000_?????_0111011")
  val DIVW  = Inst("DIVW", "b0000001_?????_?????_100_?????_0111011")
  val DIVUW = Inst("DIVUW", "b0000001_?????_?????_101_?????_0111011")
  val REMW  = Inst("REMW", "b0000001_?????_?????_110_?????_0111011")
  val REMUW = Inst("REMUW", "b0000001_?????_?????_111_?????_0111011")

  val rv32mInsts = Seq(MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU)
  val rv64mInsts = rv32mInsts ++ Seq(MULW, DIVW, DIVUW, REMW, REMUW)
}

// scalafmt: { maxColumn = 200 }

/** “M” Standard Extension for Integer Multiplication and Division
  *
  *   - riscv-spec-20191213
  *   - Chapter 7: “M” Standard Extension for Integer Multiplication and
  *     Division, Version 2.0
  */
trait MExtension extends BaseCore with CommonDecode with MExtensionInsts with CheckTool { this: IBase =>
  // - Table 7.1: Semantics for division by zero and division overflow.
  // : L is the width of the operation in bits: XLEN for DIV[U] and REM[U],
  // : or 32 for DIV[U]W and REM[U]W.
  def opDIV(divisor: UInt, dividend: UInt, L: Int): UInt = {
    val minimumSigned = (-(BigInt(1) << (L - 1))).S(L.W).asUInt
    MuxCase(
      (divisor.asSInt / dividend.asSInt)(L - 1, 0).asUInt, // (L-1, 0) cut extra bit in double sign bit
      Seq(
        (dividend === 0.U(L.W))                                      -> -1.S(L.W).asUInt,
        (divisor === minimumSigned && dividend === -1.S(L.W).asUInt) -> minimumSigned
      )
    )
  }
  def opDIVU(divisor: UInt, dividend: UInt, L: Int): UInt = {
    MuxCase(
      divisor / dividend,
      Seq(
        (dividend === 0.U(L.W)) -> Fill(L, 1.U(1.W))
      )
    )
  }
  def opREM(divisor: UInt, dividend: UInt, L: Int): UInt = {
    val minimumSigned = (-(BigInt(1) << (L - 1))).S(L.W).asUInt
    MuxCase(
      (divisor.asSInt % dividend.asSInt).asUInt,
      Seq(
        (dividend === 0.U(L.W))                                      -> divisor,
        (divisor === minimumSigned && dividend === -1.S(L.W).asUInt) -> 0.U(L.W)
      )
    )
  }
  def opREMU(divisor: UInt, dividend: UInt, L: Int): UInt = {
    MuxCase(
      divisor % dividend,
      Seq(
        (dividend === 0.U(L.W)) -> divisor
      )
    )
  }

  def opMULDIV(rd: UInt, rs1: UInt, rs2: UInt, func: (UInt, UInt) => UInt): Unit = {
    updateDestReg(rd, func(getSrc1Reg(rs1), getSrc2Reg(rs2)))
  }

  def doMExtension(singleInst: Inst): Unit = {
    singleInst match {
      case MUL                       => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => (a * b)(XLEN - 1, 0))
      case MULH                      => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => (a.asSInt * b.asSInt).asUInt(XLEN * 2 - 1, XLEN))
      case MULHSU                    => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => (a.asSInt * b).asUInt(XLEN * 2 - 1, XLEN))
      case MULHU                     => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => (a * b)(XLEN * 2 - 1, XLEN))
      case DIV                       => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => opDIV(a, b, XLEN))
      case DIVU                      => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => opDIVU(a, b, XLEN))
      case REM                       => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => opREM(a, b, XLEN))
      case REMU                      => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => opREMU(a, b, XLEN))
      case MULW if config.XLEN == 64 => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => signExt((a(31, 0) * b(31, 0))(31, 0), XLEN))
      case DIVW if config.XLEN == 64 => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => signExt(opDIV(a(31, 0), b(31, 0), 32), XLEN))

      case DIVUW if config.XLEN == 64 => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => signExt(opDIVU(a(31, 0), b(31, 0), 32), XLEN))
      case REMW if config.XLEN == 64  => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => signExt(opREM(a(31, 0), b(31, 0), 32), XLEN))
      case REMUW if config.XLEN == 64 => decodeR; opMULDIV(rd, rs1, rs2, (a, b) => signExt(opREMU(a(31, 0), b(31, 0), 32), XLEN))
      case _                          =>
    }
  }

  def doRVM: Unit = {
    config.XLEN match {
      case 32 => rv32mInsts.map(rv32mInst => when(rv32mInst(inst)) { doMExtension(rv32mInst) })
      case 64 => rv64mInsts.map(rv64mInst => when(rv64mInst(inst)) { doMExtension(rv64mInst) })
    }
  }

}

// scalafmt: { maxColumn = 120 } (back to defaults)
