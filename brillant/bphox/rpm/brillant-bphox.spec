%define project bphox
Summary:	The B/PhoX project for BRILLANT
Name:		brillant-bphox
Version:	0.1
Release:	0
License:	GPL
Group:		Devel
Source:		%{name}-%{version}.tar.bz2
Url:		http://jerome.rocheteau.free.fr
BuildRoot:	%_tmppath/%name
BuildRequires:	libc6, libncurses5, ocaml, ocaml-base, phox, debhelper
Requires:	phox, chronos, xsltproc

%description
 This package provides
  * an XSL translation from B/Xml to B/PhoX
  * a PhoX library for B 
  * a Chronos that launch and kill process after time-out
 The aim of B/PhoX is to apply the PhoX proof assistant 
 onto the proof obligations generated from a B project.

%prep

%setup -q -n %{project}

%build

%make

%install 

%clean

%files 
%defattr(-,root,root,-)
/%{_bindir}/%{project}
/%{_sharedir}/brillant/bphox/*
/%{_sharedir}/brillant/bxml/xsl/*

%changelog

* Tue Oct 7 2003 Jerome Rocheteau <rocheteau@phenix>
- Initial Release.
