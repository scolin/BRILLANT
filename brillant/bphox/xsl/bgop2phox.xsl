<!-- $Id$ -->

<xsl:stylesheet 
	version="1.0" 
	xmlns:xsl="http://www.w3.org/1999/XSL/Transform" 
	xmlns="http://www.w3.org/TR/REC-html40">

<xsl:output method="text" omit-xml-declaration="yes"/>

<xsl:template match="ProofObligation">
<xsl:text> 
add_path "/usr/share/brillant/bphox/".
Import Blib.
flag auto_lvl 2.
flag auto_type true.
theorem op 
</xsl:text>
 <xsl:apply-templates select="child::idList" mode="variables"/>
 <xsl:apply-templates select="child::Predicate" mode="top"/>
 <xsl:text>.
Try intros ;; auto.
save.
 </xsl:text>
</xsl:template>

<xsl:template match="idList" mode="variables">
  <xsl:text>/\</xsl:text>
  <xsl:for-each select="child::id" mode="variables">
    <xsl:value-of select="." />
    <xsl:if test="position()!=last()">
      <xsl:text>,</xsl:text>
    </xsl:if>
  </xsl:for-each>
</xsl:template>

<xsl:template match="id" mode="variables">
  <xsl:choose> 
  <xsl:when test="self::node()=TRUE">
  </xsl:when>
  <xsl:when test="self::node()=FALSE">
  </xsl:when>
  <xsl:when test="self::node()=BOOL">
  </xsl:when>
  <xsl:otherwise>
    <xsl:value-of select="self::node()" />
    </xsl:otherwise>
  </xsl:choose> 
</xsl:template>

<!-- We want to replace the big conjunction in hypothesis (if there's
one) with a list of implications, to ease PhoX's automatic proving -->

<xsl:template match="Predicate" mode="top">
 <xsl:choose>
  <xsl:when test=" name(child::node())= 'Implies'">
   <xsl:apply-templates select="child::Implies" mode="split"/>
  </xsl:when>
  <xsl:otherwise>
   <xsl:apply-templates select="child::node()"/>
  </xsl:otherwise>
 </xsl:choose>
</xsl:template>


<xsl:template match="Implies" mode="split">
 <xsl:text>( 
 </xsl:text>
 <xsl:apply-templates select="child::node()[position()=1]" mode="hypothesis"/>
 <xsl:text>
 </xsl:text>
 <xsl:text> -> (
 </xsl:text>
 <xsl:apply-templates select="child::node()[position()=2]"/>
 <xsl:text> ) )
 </xsl:text>
</xsl:template>


<xsl:template match="And" mode="hypothesis">
 <xsl:apply-templates select="child::node()[position()=1]" mode="hypothesis"/>
 <xsl:text> -> 
</xsl:text>
 <xsl:apply-templates select="child::node()[position()=2]" mode="hypothesis"/>
</xsl:template>

<xsl:template match="PredParen" mode="hypothesis">
 <xsl:choose>  
  <xsl:when test ='child::node()=And' >
   <xsl:apply-templates select="child::node()" mode="hypothesis"/>
  </xsl:when>
  <xsl:when test ='child::node()=PredParen' >
   <xsl:apply-templates select="child::node()" mode="hypothesis"/>
  </xsl:when>
  <xsl:otherwise>
   <xsl:apply-templates select="self::node()"/>
  </xsl:otherwise>
 </xsl:choose> 
</xsl:template>

<xsl:template match="*" mode="hypothesis">
 <xsl:apply-templates select="self::node()"/>
</xsl:template>

<!-- Now "naive" handling of the xml structure -->

<xsl:template match="PredParen">
 <xsl:apply-templates select="child::node()"/>
</xsl:template>

<xsl:template match="Neg">
 <xsl:text>~ (</xsl:text>
 <xsl:apply-templates select="child::node()"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="And">
 <xsl:text>(</xsl:text>
 <xsl:apply-templates select="child::node()[position()=1]"/>
 <xsl:text> &amp; </xsl:text>
 <xsl:apply-templates select="child::node()[position()=2]"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Or">
 <xsl:text>(</xsl:text>
 <xsl:apply-templates select="child::node()[position()=1]"/>
 <xsl:text> or </xsl:text>
 <xsl:apply-templates select="child::node()[position()=2]"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Implies">
 <xsl:text>(</xsl:text>
 <xsl:apply-templates select="child::node()[position()=1]"/>
 <xsl:text> -> </xsl:text>
 <xsl:apply-templates select="child::node()[position()=2]"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Equiv">
 <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text>  &lt;-&gt;  </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Exists">
  <xsl:text>\/</xsl:text>
  <xsl:apply-templates select="idList"/>
  <xsl:text> (</xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="ForAll">
  <xsl:text>/\</xsl:text>
  <xsl:apply-templates select="idList"/>
  <xsl:text> (</xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Equal">
  <xsl:text>(</xsl:text>
   <xsl:apply-templates select="child::node()[position()=1]"/>
   <xsl:text> = </xsl:text>
   <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="NotEqual">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> != </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="In">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> in </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="NotIn">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> notin </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="SubSet">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> subseteq </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="StrictSubSet">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> subset </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="NotSubSet">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> nsubseteq </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="NotStrictSubSet">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> nsubset </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="LessEqual">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> &lt;= </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Less">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> &lt; </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="GreaterEqual">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> &gt;= </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]" />
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Greater">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::node()[position()=1]"/>
  <xsl:text> &gt; </xsl:text>
  <xsl:apply-templates select="child::node()[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Predicate">
 <xsl:text>(</xsl:text>
 <xsl:apply-templates select="child::node()"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Expr">
  <xsl:apply-templates select="*"/>
</xsl:template>

<xsl:template match="ExprParen">
  <xsl:apply-templates select="*"/>
</xsl:template>

<xsl:template match="MAXINT">
  <xsl:text>MAXINT</xsl:text>
</xsl:template>

<xsl:template match="MININT">
  <xsl:text>MININT</xsl:text>
</xsl:template>

<xsl:template match="Minus"> 
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> sub </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="UMinus">
  <xsl:text>(opp </xsl:text>
  <xsl:apply-templates select="Expr"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Plus">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> plus </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Mul">
 <xsl:text>(</xsl:text>
 <xsl:apply-templates select="child::*[position()=1]"/>
 <xsl:text> mult </xsl:text>
 <xsl:apply-templates select="child::*[position()=2]"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Div">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> div </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Modulo">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> mod </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Puissance">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> exp </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Succ">
  <xsl:text>(succ </xsl:text>
  <xsl:apply-templates select="Expr"/> 
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Min">
  <xsl:text>(min </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Max">
  <xsl:text>(max </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Card">
  <xsl:text>(card </xsl:text>
  <xsl:apply-templates select="Expr"/>
<xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="PI">
  <xsl:text>(Pi </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=3]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="SIGMA">
  <xsl:text>(Sigma </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=3]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="LAMBDA">
  <xsl:text>( </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=3]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Maplet">
  <xsl:for-each select="*">
    <xsl:apply-templates select="."/>
    <xsl:if test="position()!=last()">
      <xsl:text>,</xsl:text>
    </xsl:if>
  </xsl:for-each>
  <!--  <xsl:for-each select="*">
    <xsl:choose>
      <xsl:when test="position()=1">
        <xsl:apply-templates select="."/>
      </xsl:when>
      <xsl:otherwise>
        <xsl:text> \BMap </xsl:text>
        <xsl:apply-templates select="."/>
      </xsl:otherwise>
    </xsl:choose>
  </xsl:for-each> -->
</xsl:template>

<xsl:template match="SetPredefined">
  <xsl:apply-templates select="*"/>
</xsl:template>

<xsl:template match="NAT">
  <xsl:text>N</xsl:text>
</xsl:template>

<xsl:template match="INT">
  <xsl:text>Z</xsl:text>
</xsl:template>

<xsl:template match="BOOL">
  <xsl:text>B</xsl:text>
</xsl:template>

<xsl:template match="INTEGER">
  <xsl:text>INT</xsl:text>
</xsl:template>

<xsl:template match="NATURAL">
  <xsl:text>NAT</xsl:text>
</xsl:template>

<xsl:template match="NAT1">
  <xsl:text>Nstar</xsl:text>
</xsl:template>

<xsl:template match="NATURAL1">
  <xsl:text>NATstar</xsl:text>
</xsl:template>

<xsl:template match="SetEmpty">
  <xsl:text>emptyset</xsl:text>
</xsl:template>

<xsl:template match="STRING">
</xsl:template>

<xsl:template match="SetCompr">
  <xsl:text>\o (</xsl:text>
  <xsl:for-each select="*">
    <xsl:text>(o = </xsl:text>
    <xsl:apply-templates select="."/>
    <xsl:text>)</xsl:text>
    <xsl:if test="position()!=last()">
      <xsl:text> or </xsl:text>
    </xsl:if>
  </xsl:for-each>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="SetEnum">
  <xsl:text>\o (</xsl:text>
  <xsl:for-each select="*">
    <xsl:text>(o = </xsl:text>
    <xsl:apply-templates select="."/>
    <xsl:text>)</xsl:text>
    <xsl:if test="position()!=last()">
      <xsl:text> or </xsl:text>
    </xsl:if>
  </xsl:for-each>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Pow">
  <xsl:text>(part </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="PowOne">
  <xsl:text>(part1 </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Fin">
  <xsl:text>(finite </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="FinOne">
  <xsl:text>(finite1 </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="InterSets">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> inter </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="UnionSets">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> union </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="SetMinus"> 
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> minus </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="InterQ">
  <xsl:text>(INTER </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=3]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="UnionQ">
  <xsl:text>(UNION </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=3]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="UnionG">
  <xsl:text>(Union </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="InterG">
  <xsl:text>(Inter </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>


<xsl:template match="CartesianProd">
 <xsl:text>(</xsl:text>
 <xsl:apply-templates select="child::*[position()=1]"/>
 <xsl:text> times </xsl:text>
 <xsl:apply-templates select="child::*[position()=2]"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="RelSet">
  <xsl:text>(relation </xsl:text>
<xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
<xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Identity">
  <xsl:text>(id </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Tilde">
</xsl:template>

<xsl:template match="PrjOne">
  <xsl:text>(prj1 </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text> )</xsl:text>
</xsl:template>

<xsl:template match="PrjTwo">
  <xsl:text>(prj2 </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="RelSeqComp">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> ; </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="ParallelComp">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> || </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="RelProd">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> &gt;&lt; </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="RelIter">
  <xsl:text>(relation.iter </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Closure">
  <xsl:text>(closure </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="ClosureOne">
  <xsl:text>(closure1 </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Dom"> 
  <xsl:text>(dom </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Ran"> 
  <xsl:text>(ran </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="DomSubstract">
  <xsl:text>(domain.substract </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="RanSubstract">
  <xsl:text>(ran.substract </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="DomRestrict">
  <xsl:text>(domain.restriction </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="RanRestrict">
  <xsl:text>(ran.restriction </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="PartialFunc">
  <xsl:text>(partial.function </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="TotalFunc">
  <xsl:text>(total.function </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text> )</xsl:text> 
</xsl:template>

<xsl:template match="PartialInj">
  <xsl:text>(partial.injective </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text> 
</xsl:template>

<xsl:template match="TotalInj">
  <xsl:text>(total.injective </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text> 
</xsl:template>

<xsl:template match="PartialSurj">
  <xsl:text>(partial.surjective </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text> 
</xsl:template>

<xsl:template match="TotalSurj">
  <xsl:text>(total.surjective </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text> 
</xsl:template>

<xsl:template match="PartialBij">
  <xsl:text>(partial.bijective </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text> 
</xsl:template>

<xsl:template match="TotalBij">
  <xsl:text>(total.bijective </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text> 
</xsl:template>

<xsl:template match="BoolEvaluation">
 <xsl:apply-templates select="child::*"/>
</xsl:template>

<xsl:template match="Lambda">
  <xsl:text>\</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> (</xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text> &amp; </xsl:text>
  <xsl:apply-templates select="child::*[position()=3]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="ExprFunCall">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> app (</xsl:text>
  <xsl:for-each select="child::ExprList/*">
    <xsl:apply-templates select="."/>
    <xsl:if test="position()!=last()">
      <xsl:text>,</xsl:text>
    </xsl:if>
  </xsl:for-each>
  <xsl:text>))</xsl:text>
</xsl:template>

<xsl:template match="RelFnc">
  <xsl:text>(relation.of.function </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="FncRel">
  <xsl:text>(function.of.relation </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Seq">
  <xsl:text>(seq </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="SeqOne">
  <xsl:text>(seq1 </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="ISeq">
  <xsl:text>(iseq </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="ISeqOne">
  <xsl:text>(iseq1 </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Perm">
  <xsl:text>(perm </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Size">
  <xsl:text>(lenght </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="First">
  <xsl:text>(head </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Last">
  <xsl:text>(last </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Tail">
  <xsl:text>(tail </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Front">
  <xsl:text>(front </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Rev">
  <xsl:text>(rev </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="AppendSeq">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> gets </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="ConcatSeq">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> @ </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="PrependSeq">
  <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> :: </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="PrefixSeq">
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> \SeqPref </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
</xsl:template>

<xsl:template match="SuffixSeq">
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> \SeqSuff </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
</xsl:template>

<xsl:template match="Conc">
  <xsl:text>(conc </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Tree">
  <xsl:apply-templates select="Expr"/>
</xsl:template>

<xsl:template match="BTree">
  <xsl:apply-templates select="Expr"/>
</xsl:template>

<xsl:template match="Const">
  <xsl:text>(const </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text>,</xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Top">
  <xsl:text>(top </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Sons">
  <xsl:text>(sons </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Prefix">
  <xsl:text>(prefix </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Postfix">
  <xsl:text>(postfix </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="SizeT">
  <xsl:text>(sizet </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Mirror">
  <xsl:text>(mirror </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Rank">
  <xsl:text>(rank </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text>,</xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Father">
  <xsl:text>(father </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text>,</xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Son">
  <xsl:text>(son </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text>,</xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Subtree">
  <xsl:text>(subtree </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text>,</xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Arity">
  <xsl:text>(arity </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text>,</xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Bin">
  <xsl:text>(bin </xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text>,</xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
  <xsl:text>,</xsl:text>
  <xsl:apply-templates select="child::*[position()=3]"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Left">
  <xsl:text>(left </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Right">
  <xsl:text>(right </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="Infix">
  <xsl:text>(infix </xsl:text>
  <xsl:apply-templates select="Expr"/>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="ExprSequence">
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text>,</xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
</xsl:template>

<xsl:template match="NatSetRange">
 <xsl:text>(</xsl:text>
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> interval </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
 <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="OverRideFwd">
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> &lt;+ </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
</xsl:template>

<xsl:template match="OverRideBck">
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> +&gt; </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
</xsl:template>

<xsl:template match="ExprId">
  <xsl:apply-templates select="."/>
</xsl:template>

<xsl:template match="ExprList">
  <xsl:for-each select="*">
    <xsl:apply-templates select="."/>
    <xsl:if test="position()!=last()">
      <xsl:text>,</xsl:text>
    </xsl:if>
  </xsl:for-each>
</xsl:template>

<xsl:template match="Assign">
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> := </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
</xsl:template>

<!--
<xsl:template match="Records">
    <xsl:text> rec(</xsl:text>
    <xsl:for-each select="*">
    <xsl:apply-templates select="."/>
    <xsl:if test="position()!=last()">
      <xsl:text>, </xsl:text>
    </xsl:if>
  </xsl:for-each>
    <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="RecordAccess">
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text>'</xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
</xsl:template>

<xsl:template match="RecWithFields">
  <xsl:text>
struct(
  </xsl:text>
  <xsl:for-each select="*">
    <xsl:apply-templates select="."/>
    <xsl:if test="position()!=last()">
      <xsl:text>, </xsl:text>
    </xsl:if>
  </xsl:for-each>
  <xsl:text>)</xsl:text>
</xsl:template>

<xsl:template match="RecordItem">
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> : </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
</xsl:template>

<xsl:template match="Field">
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> : </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
</xsl:template>

<xsl:template match="SetEqualRecord">
  <xsl:apply-templates select="child::*[position()=1]"/>
  <xsl:text> := </xsl:text>
  <xsl:apply-templates select="child::*[position()=2]"/>
</xsl:template>
-->

<xsl:template match="id">
  <xsl:choose> 
  <xsl:when test="self::node()=TRUE">
    <xsl:text>True</xsl:text>
  </xsl:when>
  <xsl:when test="self::node()=FALSE">
    <xsl:text>False</xsl:text>
  </xsl:when>
  <xsl:when test="self::node()=BOOL">
    <xsl:text>B</xsl:text>
  </xsl:when>
  <xsl:otherwise>
    <xsl:value-of select="self::node()" />
    </xsl:otherwise>
  </xsl:choose> 
</xsl:template>

<xsl:template match="idList">
  <xsl:for-each select="child::id">
    <xsl:value-of select="." />
    <xsl:if test="position()!=last()">
      <xsl:text>,</xsl:text>
    </xsl:if>
  </xsl:for-each>
</xsl:template>

<xsl:template match="Number">
  <xsl:choose> 
  <xsl:when test="self::node()=0">
    <xsl:text>zero</xsl:text>
  </xsl:when>
  <xsl:when test="self::node()=1">
    <xsl:text>one</xsl:text>
  </xsl:when>
  <xsl:when test="self::node()=2">
    <xsl:text>two</xsl:text>
  </xsl:when>
  <xsl:otherwise>
    <xsl:value-of select="self::node()" />
    </xsl:otherwise>
  </xsl:choose> 
</xsl:template>

</xsl:stylesheet>
