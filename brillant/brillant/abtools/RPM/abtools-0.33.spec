Summary: ABTOOLS (Another's B Tools) est un environnement de developpement pour la methode B. 
Name: abtools
Version: 0.33
Release: 1
URL: 
Source0: %{name}-%{version}.tar.gz
License: LGPL
Group: 
BuildRoot: %{_tmppath}/%{name}-root

%description
ABTOOLS (Another's B Tools) est un environnement de developpement pour la methode B. 

%prep
%setup -q

%build

%install
rm -rf $RPM_BUILD_ROOT

%clean
rm -rf $RPM_BUILD_ROOT

%files
%defattr(-,root,root)


%changelog
* Sat Jun  1 2002 jean-louis.boulanger <jl.boulanger@wanadoo.fr>
- Initial build.


